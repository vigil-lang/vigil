# Vigil in editors

The language server is part of the compiler: `vigil lsp` speaks the
Language Server Protocol on stdin and stdout. It gives:

- the diagnostics of `vigil check`, while you type;
- hover (types, signatures, maps), go to definition (also into the
  standard library, and from the names of types and imports), references
  and highlights;
- completion of names, members after `.` and decorators after `@`, and
  signature help;
- the outline of a file, semantic highlighting, and the inferred types of
  variables as inlay hints;
- formatting (`vigil fmt`) and renaming of local variables;
- above each program, a code lens with its instructions, its stack and the
  work of the verifier, measured when a file is saved (with clang), the
  errors of the kernel limits as diagnostics, and the LLVM IR of the
  project (commands `vigil.build` and `vigil.showIr`);
- the setting `vigil.kernel`, to check for another kernel than the ones of
  `vigil.toml`.

This directory has the integrations with VS Code, Neovim and Emacs. The
install script of the website installs them for the editors it finds:

```sh
curl -fsSL https://vigil-lang.github.io/install.sh | sh                        # asks
curl -fsSL https://vigil-lang.github.io/install.sh | VIGIL_EDITORS=none sh      # the compiler only
curl -fsSL https://vigil-lang.github.io/install.sh | sh -s -- --editors=nvim    # one editor
```

To install them by hand, take `vigil.vsix` and `vigil-editors.tar.gz` from
the release of your compiler, or this directory.

## VS Code (and VSCodium, Cursor)

```sh
code --install-extension vigil-lang.vigil     # from the Marketplace or Open VSX
code --install-extension vigil.vsix           # or from the release
```

The extension highlights `.vg` files and starts `vigil lsp`. Settings:
`vigil.server.path` (the `vigil` command, `vigil` on the `PATH` by default),
`vigil.kernel` and `vigil.trace.server`. The command palette has "Vigil:
Build and measure the programs", "Vigil: Show the LLVM IR" and "Vigil:
Restart the language server".

## Neovim 0.11+

`nvim/` is a Neovim package. Copy it to the `pack` directory of your data
directory; Neovim loads it at startup, without changes to your `init.lua`:

```sh
data=$(nvim --headless -u NONE -c 'lua io.stdout:write(vim.fn.stdpath("data"))' -c 'qa!')
mkdir -p "$data/site/pack/vigil/start"
cp -R nvim "$data/site/pack/vigil/start/vigil"
```

It detects `.vg`, highlights and indents Vigil, and enables the language
server (`lsp/vigil.lua`) when `vigil` is on the `PATH`. In `init.lua`,
`vim.g.vigil_lsp = false` turns the server off, and
`vim.lsp.config("vigil", { cmd = { "/path/to/vigil", "lsp" } })` changes the
command, and `vim.lsp.config("vigil", { settings = { vigil = { kernel =
"linux-5.15" } } })` the kernel. The code lenses show in Vigil buffers, and
`:VigilBuild` and `:VigilShowIr` run the two commands. To uninstall, remove
the directory.

Before 0.11, with nvim-lspconfig, the same server is:

```lua
require("lspconfig.configs").vigil = {
  default_config = {
    cmd = { "vigil", "lsp" },
    filetypes = { "vigil" },
    root_dir = require("lspconfig.util").root_pattern("vigil.toml", ".git"),
  },
}
require("lspconfig").vigil.setup({})
```

## Emacs 29+

`emacs/vigil-mode.el` is a package: `M-x package-install-file` on it, or

```sh
emacs --batch --eval '(progn (package-initialize) (package-install-file "emacs/vigil-mode.el"))'
```

It highlights and indents `.vg` files and tells Eglot how to start the
server: `M-x eglot` in a Vigil buffer. To start it always, in `init.el`:

```elisp
(add-hook 'vigil-mode-hook #'eglot-ensure)
```

`vigil-server-command` changes the command. Eglot does not show code
lenses: `C-c C-b` (`vigil-build`) builds the project and `C-c C-i`
(`vigil-show-ir`) opens its LLVM IR. The kernel goes in
`eglot-workspace-configuration`, as `'(:vigil (:kernel "linux-5.15"))`. To
uninstall, `M-x package-delete` on `vigil-mode`.

## Other editors

Any editor that can run a language server on stdio works with
`vigil lsp` for the files `*.vg`, with the root at `vigil.toml`: Helix,
Kate, Sublime Text with its LSP package, and others.

## Publishing

Each release of the compiler has `vigil.vsix` and `vigil-editors.tar.gz`,
built by `release.yml`, which the install scripts use. Two things are left
to the maintainers:

- **A license.** The repository has none, so the extension is packaged with
  `--skip-license`. Once there is a `LICENSE` at the root, copy it to
  `vscode/`, add its SPDX name as `"license"` in `vscode/package.json` and
  in the header of `emacs/vigil-mode.el`, and drop `--skip-license` from
  `package.json` and `release.yml`.
- **The extension stores.** Create the publisher `vigil-lang` on the Visual
  Studio Marketplace (https://marketplace.visualstudio.com/manage, with an
  Azure DevOps personal access token with the scope "Marketplace: Manage")
  and the namespace `vigil-lang` on Open VSX (https://open-vsx.org, with an
  Eclipse account and an access token; `npx ovsx create-namespace
  vigil-lang -p TOKEN`). Then set the secrets `VSCE_PAT` and `OVSX_PAT` of
  the repository: `release.yml` publishes the extension of each release on
  both. Until then, `code --install-extension vigil-lang.vigil` does not
  find it, and the install scripts use the `.vsix` of the release.

## Tests

`tests/run.sh [VIGIL]` runs the Neovim and Emacs integrations against the
server, in scratch directories, when the editors are installed: highlighting
and indentation, diagnostics, hover, code lenses and the LLVM IR.
`tests/vscode.sh [VIGIL]` runs the VS Code extension in VS Code or VSCodium
under a virtual display (`xvfb-run`), after `npm install` in `vscode/`. A
test of the compiler checks that the three grammars know every keyword of
the lexer, and that the versions follow the compiler's.
