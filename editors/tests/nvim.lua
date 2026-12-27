-- The Neovim package against the language server: run by tests/run.sh with
-- the package installed in a scratch data directory and `vigil` on the
-- PATH. Exits with 1 on a failure.
local file = assert(os.getenv("VIGIL_TEST_FILE"), "set VIGIL_TEST_FILE")
local failures = 0
local function check(ok, what)
  io.stdout:write((ok and "ok   " or "FAIL ") .. what .. "\n")
  if not ok then
    failures = failures + 1
  end
end

vim.cmd.edit(file)
check(vim.bo.filetype == "vigil", "filetype is vigil (" .. vim.bo.filetype .. ")")
check(vim.b.current_syntax == "vigil", "the syntax file is loaded")
check(vim.bo.shiftwidth == 4 and vim.bo.expandtab, "four spaces")
check(vim.bo.indentexpr ~= "", "an indent expression")

local attached = vim.wait(10000, function()
  return #vim.lsp.get_clients({ bufnr = 0, name = "vigil" }) > 0
end, 50)
check(attached, "the language server is attached")

-- the file has one type error, reported by the server
local reported = vim.wait(10000, function()
  return #vim.diagnostic.get(0) > 0
end, 50)
local diags = vim.diagnostic.get(0)
check(reported and diags[1].source == "vigil", "a diagnostic from vigil")
if diags[1] then
  io.stdout:write("     " .. diags[1].message:gsub("\n.*", "") .. "\n")
end

-- hover on the call of `add`, on line 13
local line = vim.fn.search("add(p", "n")
local col = vim.fn.getline(line):find("add%(p") - 1
local params = {
  textDocument = vim.lsp.util.make_text_document_params(0),
  position = { line = line - 1, character = col },
}
local results = vim.lsp.buf_request_sync(0, "textDocument/hover", params, 5000) or {}
local text = ""
for _, r in pairs(results) do
  if r.result then
    text = r.result.contents.value
  end
end
check(text:find("add%(a: u32, b: u32%)") ~= nil, "hover shows the signature of add")

-- a file without errors: the code lenses of its program and the LLVM IR
vim.cmd.edit(os.getenv("VIGIL_TEST_OK"))
local ok_buf = vim.api.nvim_get_current_buf()
vim.wait(10000, function()
  return #vim.lsp.get_clients({ bufnr = ok_buf, name = "vigil" }) > 0
end, 50)
local lenses = {}
vim.wait(10000, function()
  lenses = vim.lsp.codelens.get({ bufnr = ok_buf })
  return #lenses > 0
end, 50)
local title = lenses[1] and lenses[1].lens.command and lenses[1].lens.command.title or ""
check(title:find("^@xdp") ~= nil, "a code lens on the program (" .. title .. ")")
check(vim.fn.exists(":VigilShowIr") == 2, "the command :VigilShowIr")
vim.cmd("VigilShowIr")
local shown = vim.wait(10000, function()
  return vim.api.nvim_buf_get_name(0):find("%.ll$") ~= nil
end, 50)
check(shown, "the LLVM IR opens (" .. vim.api.nvim_buf_get_name(0) .. ")")

vim.cmd((failures == 0 and "qall!" or "cquit!"))
