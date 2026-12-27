-- Starts the Vigil language server for `.vg` files when `vigil` is
-- installed (Neovim 0.11+). Set `vim.g.vigil_lsp = false` in init.lua to
-- turn it off, or change the command there with
-- `vim.lsp.config("vigil", { cmd = { "/path/to/vigil", "lsp" } })`.
if vim.g.loaded_vigil then
  return
end
vim.g.loaded_vigil = true

if vim.fn.has("nvim-0.11") == 0 or vim.g.vigil_lsp == false then
  return
end
local cmd = (vim.lsp.config.vigil or {}).cmd
local exe = type(cmd) == "table" and cmd[1] or "vigil"
if vim.fn.executable(exe) == 1 then
  vim.lsp.enable("vigil")
end

-- The code lenses of the server (the measures of each program, the LLVM
-- IR) and its commands, in the buffers it is attached to.
local function command(name)
  return function()
    local bufnr = vim.api.nvim_get_current_buf()
    local client = vim.lsp.get_clients({ bufnr = bufnr, name = "vigil" })[1]
    if not client then
      vim.notify("the Vigil language server is not running here", vim.log.levels.WARN)
      return
    end
    client:request("workspace/executeCommand", {
      command = name,
      arguments = { vim.uri_from_bufnr(bufnr) },
    }, nil, bufnr)
  end
end

vim.api.nvim_create_autocmd("LspAttach", {
  callback = function(args)
    local client = vim.lsp.get_client_by_id(args.data.client_id)
    if not client or client.name ~= "vigil" then
      return
    end
    local buf = args.buf
    if vim.fn.has("nvim-0.12") == 1 then
      vim.lsp.codelens.enable(true, { bufnr = buf })
    else
      vim.lsp.codelens.refresh({ bufnr = buf })
      vim.api.nvim_create_autocmd({ "BufEnter", "InsertLeave", "BufWritePost" }, {
        buffer = buf,
        callback = function()
          vim.lsp.codelens.refresh({ bufnr = buf })
        end,
      })
    end
    vim.api.nvim_buf_create_user_command(buf, "VigilBuild", command("vigil.build"),
      { desc = "Build the project with clang and measure its programs" })
    vim.api.nvim_buf_create_user_command(buf, "VigilShowIr", command("vigil.showIr"),
      { desc = "Open the LLVM IR of the project" })
  end,
})
