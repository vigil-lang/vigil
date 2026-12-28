;;; vigil-mode.el --- Major mode for Vigil, a language for eBPF  -*- lexical-binding: t; -*-

;; Version: 0.1.3
;; Package-Requires: ((emacs "29.1"))
;; Keywords: languages
;; URL: https://vigil-lang.github.io

;; This file is not part of GNU Emacs.

;;; Commentary:

;; A major mode for Vigil (`.vg' files): highlighting, Python-style
;; indentation and `#' comments.  With Eglot, which comes with Emacs 29,
;; `M-x eglot' starts the Vigil language server (`vigil lsp'), for
;; diagnostics, completion, hover, go to definition, renaming and
;; formatting.  To start it with every Vigil buffer:
;;
;;   (add-hook 'vigil-mode-hook #'eglot-ensure)
;;
;; With the server running, `C-c C-b' (`vigil-build') builds the project
;; with clang and reports the limits of the kernel, and `C-c C-i'
;; (`vigil-show-ir') opens its LLVM IR.  To check for another kernel than
;; the ones of `vigil.toml':
;;
;;   (setq-default eglot-workspace-configuration
;;                 '(:vigil (:kernel "linux-5.15")))
;;
;; Install with `M-x package-install-file' on this file, or by the Vigil
;; install script, which does the same.

;;; Code:

(require 'cl-lib)
(require 'python)
(require 'subr-x)
(require 'url-util)

(defvar eglot-server-programs)

(defgroup vigil nil
  "Support for the Vigil language."
  :group 'languages
  :prefix "vigil-")

(defcustom vigil-server-command '("vigil" "lsp")
  "The command of the Vigil language server, for Eglot."
  :type '(repeat string))

(defcustom vigil-indent-offset 4
  "Indentation of a block in Vigil code."
  :type 'integer
  :safe #'integerp)

(defconst vigil-keywords
  '("and" "as" "break" "case" "comptime" "const" "continue" "def" "elif"
    "else" "enum" "False" "for" "from" "if" "import" "in" "match" "None"
    "not" "or" "pass" "protocol" "return" "struct" "True" "while" "map"
    "event" "type")
  "The keywords of Vigil, contextual or not.")

(defconst vigil-types
  '("u8" "u16" "u32" "u64" "usize" "i8" "i16" "i32" "i64" "bool" "f64"
    "bytes" "Option")
  "The built-in types of Vigil.")

(defconst vigil-builtins
  '("Some" "range" "print" "min" "max" "len" "stage")
  "The built-in functions of Vigil.")

(defconst vigil--name "[A-Za-z_][A-Za-z0-9_]*")

(defvar vigil-font-lock-keywords
  `((,(concat "^[ \t]*\\(@[ \t]*" vigil--name "\\)") 1 font-lock-preprocessor-face)
    (,(concat "\\_<def[ \t]+\\(" vigil--name "\\)") 1 font-lock-function-name-face)
    (,(concat "\\_<\\(?:struct\\|enum\\|protocol\\)[ \t]+\\(" vigil--name "\\)")
     1 font-lock-type-face)
    (,(concat "^[ \t]*\\(?:map\\|event\\)[ \t]+\\(" vigil--name "\\)")
     1 font-lock-constant-face)
    (,(regexp-opt '("True" "False" "None") 'symbols) . font-lock-constant-face)
    ;; contextual keywords, only where they start a declaration
    (,(concat "^[ \t]*\\(protocol\\|map\\|event\\|type\\)[ \t]+" vigil--name)
     1 font-lock-keyword-face)
    (,(regexp-opt (cl-set-difference
                   vigil-keywords
                   '("True" "False" "None" "protocol" "map" "event" "type")
                   :test #'string=)
                  'symbols)
     . font-lock-keyword-face)
    (,(regexp-opt vigil-types 'symbols) . font-lock-type-face)
    (,(concat (regexp-opt vigil-builtins 'symbols) "[ \t]*(") 1 font-lock-builtin-face)
    ("\\_<\\(?:0x[0-9a-fA-F_]+\\|0b[01_]+\\|0o[0-7_]+\\|[0-9][0-9_]*\\(?:\\.[0-9][0-9_]*\\)?\\)\\_>"
     . font-lock-constant-face))
  "Highlighting of Vigil code.")

(defvar vigil-mode-syntax-table
  (let ((table (make-syntax-table)))
    (modify-syntax-entry ?# "<" table)
    (modify-syntax-entry ?\n ">" table)
    (modify-syntax-entry ?\" "\"" table)
    (modify-syntax-entry ?' "\"" table)
    (modify-syntax-entry ?\\ "\\" table)
    (modify-syntax-entry ?_ "_" table)
    (dolist (c '(?+ ?- ?* ?/ ?% ?& ?| ?^ ?~ ?< ?> ?= ?! ??))
      (modify-syntax-entry c "." table))
    table)
  "Syntax table of `vigil-mode'.")

;;;###autoload
(define-derived-mode vigil-mode prog-mode "Vigil"
  "Major mode for Vigil, a language for eBPF."
  :syntax-table vigil-mode-syntax-table
  (setq-local comment-start "# ")
  (setq-local comment-start-skip "#+[ \t]*")
  (setq-local font-lock-defaults '(vigil-font-lock-keywords))
  (setq-local indent-tabs-mode nil)
  (setq-local tab-width vigil-indent-offset)
  ;; blocks open after `:', as in Python, so Python's indentation fits
  (setq-local python-indent-offset vigil-indent-offset)
  (setq-local python-indent-guess-indent-offset nil)
  (setq-local indent-line-function #'python-indent-line-function)
  (setq-local electric-indent-inhibit t))

(declare-function eglot-current-server "eglot")
(declare-function jsonrpc-request "jsonrpc")

(defun vigil--command (command)
  "Run COMMAND of the Vigil language server on this buffer, return its result."
  (let ((server (and (fboundp 'eglot-current-server) (eglot-current-server))))
    (unless server
      (user-error "The Vigil language server is not running here (M-x eglot)"))
    (jsonrpc-request server :workspace/executeCommand
                     (list :command command
                           :arguments (vector (concat "file://" (expand-file-name buffer-file-name)))))))

(defun vigil-build ()
  "Build the project with clang and report the limits of the kernel.
The errors appear as diagnostics; the measures of each program are shown
by editors with code lenses."
  (interactive)
  (vigil--command "vigil.build")
  (message "Vigil: built"))

(defun vigil-show-ir ()
  "Open the LLVM IR of the project of this buffer."
  (interactive)
  (let* ((result (vigil--command "vigil.showIr"))
         (uri (plist-get result :uri)))
    (if uri
        (find-file-other-window (url-unhex-string (string-remove-prefix "file://" uri)))
      (user-error "No LLVM IR: the program has errors"))))

(define-key vigil-mode-map (kbd "C-c C-b") #'vigil-build)
(define-key vigil-mode-map (kbd "C-c C-i") #'vigil-show-ir)

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.vg\\'" . vigil-mode))

;;;###autoload
(with-eval-after-load 'eglot
  (add-to-list 'eglot-server-programs
               `(vigil-mode . ,(lambda (&rest _) vigil-server-command))))

(provide 'vigil-mode)

;;; vigil-mode.el ends here
