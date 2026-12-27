-- The Vigil language server, for `vim.lsp.enable("vigil")` (Neovim 0.11+).
-- Change `cmd` with `vim.lsp.config("vigil", { cmd = { "/path/to/vigil", "lsp" } })`.
return {
  cmd = { "vigil", "lsp" },
  filetypes = { "vigil" },
  root_markers = { "vigil.toml", ".git" },
}
