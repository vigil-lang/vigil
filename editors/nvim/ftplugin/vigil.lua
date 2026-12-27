-- Vigil: four-space indentation, `#` comments
if vim.b.did_ftplugin then
  return
end
vim.b.did_ftplugin = 1

vim.bo.expandtab = true
vim.bo.shiftwidth = 4
vim.bo.softtabstop = 4
vim.bo.tabstop = 4
vim.bo.commentstring = "# %s"
vim.bo.comments = ":#"
vim.b.undo_ftplugin = "setlocal expandtab< shiftwidth< softtabstop< tabstop< commentstring< comments<"
