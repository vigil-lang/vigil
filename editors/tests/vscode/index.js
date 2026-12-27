// The VS Code extension against the language server, run by
// tests/vscode.sh inside VS Code or VSCodium (`--extensionTestsPath`).
// Opens tests/sample.vg, waits for the diagnostic of its type error and
// asks for a hover. Writes `ok`/`FAIL` lines to $VIGIL_TEST_OUT.
const fs = require("fs");
const path = require("path");
const vscode = require("vscode");

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

async function waitFor(f, ms) {
  const end = Date.now() + ms;
  while (Date.now() < end) {
    const value = await f();
    if (value) return value;
    await sleep(100);
  }
  return undefined;
}

async function run() {
  const lines = [];
  const check = (ok, what) => lines.push(`${ok ? "ok   " : "FAIL "}${what}`);
  try {
    const file = process.env.VIGIL_TEST_FILE;
    const doc = await vscode.workspace.openTextDocument(file);
    await vscode.window.showTextDocument(doc);
    check(doc.languageId === "vigil", `language is vigil (${doc.languageId})`);

    const diags = await waitFor(() => {
      const d = vscode.languages.getDiagnostics(doc.uri);
      return d.length ? d : undefined;
    }, 20000);
    check(diags && diags[0].source === "vigil", "a diagnostic from the server");
    if (diags) lines.push(`     ${diags[0].message.split("\n")[0]}`);

    const text = doc.getText();
    const offset = text.indexOf("add(p");
    const hovers = await vscode.commands.executeCommand(
      "vscode.executeHoverProvider",
      doc.uri,
      doc.positionAt(offset),
    );
    const shown = (hovers || [])
      .flatMap((h) => h.contents)
      .map((c) => (typeof c === "string" ? c : c.value))
      .join("\n");
    check(shown.includes("add(a: u32, b: u32)"), "hover shows the signature of add");

    const items = await vscode.commands.executeCommand(
      "vscode.executeCompletionItemProvider",
      doc.uri,
      doc.positionAt(text.indexOf("p.x") + 2),
    );
    const labels = (items ? items.items : []).map((i) =>
      typeof i.label === "string" ? i.label : i.label.label,
    );
    check(labels.includes("x") && labels.includes("y"), "completion after `p.` offers x and y");

    // a file without errors: the code lens of its program, and the IR
    const ok = await vscode.workspace.openTextDocument(process.env.VIGIL_TEST_OK);
    await vscode.window.showTextDocument(ok);
    const lenses = await waitFor(async () => {
      const l = await vscode.commands.executeCommand("vscode.executeCodeLensProvider", ok.uri);
      return l && l.length && l[0].command ? l : undefined;
    }, 20000);
    const title = lenses ? lenses[0].command.title : "";
    check(title.startsWith("@xdp"), `a code lens on the program (${title})`);
    await vscode.commands.executeCommand("vigil.showIrCurrent");
    const irEditor = await waitFor(() => {
      const editor = vscode.window.activeTextEditor;
      return editor && editor.document.fileName.endsWith(".ll") ? editor : undefined;
    }, 20000);
    check(Boolean(irEditor), "the LLVM IR opens");
  } catch (error) {
    check(false, `error: ${error.stack || error}`);
  }
  fs.writeFileSync(process.env.VIGIL_TEST_OUT, lines.join("\n") + "\n");
}

module.exports = { run };
