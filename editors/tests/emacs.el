;;; emacs.el --- vigil-mode with Eglot against the language server  -*- lexical-binding: t; -*-

;; Run by tests/run.sh: the package installed with `package-install-file'
;; in a scratch directory, `vigil' on the PATH.  Exits with 1 on a failure.

(require 'package)
(package-initialize)
(require 'eglot)

(defvar failures 0)
(defun check (ok what)
  (princ (format "%s%s\n" (if ok "ok   " "FAIL ") what))
  (unless ok (setq failures (1+ failures))))

(find-file (car command-line-args-left))
(check (eq major-mode 'vigil-mode) (format "major mode is vigil-mode (%s)" major-mode))
(check (equal comment-start "# ") "comments with #")
(goto-char (point-min))
(re-search-forward "^    p = ")
(end-of-line)
(newline-and-indent)
(check (= (current-column) 4) "a new line in a block is indented by 4")
(revert-buffer t t t)

(eglot-ensure)
;; eglot-ensure starts the server after the next command; batch mode has none
(run-hooks (quote post-command-hook))
(let ((deadline (+ (float-time) 15)))
  (while (and (not (eglot-current-server)) (< (float-time) deadline))
    (accept-process-output nil 0.1)))
(check (eglot-current-server) "Eglot connected to the language server")

(let ((deadline (+ (float-time) 15)) diags)
  (while (and (null (setq diags (flymake-diagnostics))) (< (float-time) deadline))
    (accept-process-output nil 0.1))
  (check diags "a diagnostic from the server")
  (when diags
    (princ (format "     %s\n" (car (split-string (flymake-diagnostic-text (car diags)) "\n"))))))

(goto-char (point-min))
(re-search-forward "add(p")
(backward-char 5)
(let* ((server (eglot-current-server))
       (hover (and server
                   (jsonrpc-request server :textDocument/hover
                                    (eglot--TextDocumentPositionParams))))
       (text (and hover (plist-get (plist-get hover :contents) :value))))
  (check (and text (string-match-p "add(a: u32, b: u32)" text))
         "hover shows the signature of add"))

;; a file without errors: the LLVM IR of its project
(find-file (cadr command-line-args-left))
(eglot-ensure)
(run-hooks (quote post-command-hook))
(let ((deadline (+ (float-time) 15)))
  (while (and (not (eglot-current-server)) (< (float-time) deadline))
    (accept-process-output nil 0.1)))
(condition-case err
    (progn
      (vigil-show-ir)
      (check (string-suffix-p ".ll" (buffer-file-name (window-buffer (selected-window))))
             (format "vigil-show-ir opens the LLVM IR (%s)" (buffer-name))))
  (error (check nil (format "vigil-show-ir: %S" err))))

(kill-emacs (if (= failures 0) 0 1))
