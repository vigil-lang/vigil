// The Vigil extension: starts the language server (`vigil lsp`) for `.vg`
// files. Highlighting comes from the TextMate grammar, refined by the
// semantic tokens of the server.

const vscode = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");

let client;

function start(context) {
  const config = vscode.workspace.getConfiguration("vigil");
  const command = config.get("server.path") || "vigil";
  const server = { command, args: ["lsp"] };
  client = new LanguageClient(
    "vigil",
    "Vigil",
    { run: server, debug: server },
    {
      documentSelector: [
        { scheme: "file", language: "vigil" },
        { scheme: "untitled", language: "vigil" },
      ],
      initializationOptions: { kernel: config.get("kernel") || "" },
      synchronize: {
        // the settings `vigil.*` go to the server when they change
        configurationSection: "vigil",
        fileEvents: vscode.workspace.createFileSystemWatcher("**/{*.vg,vigil.toml,vigil.lock}"),
      },
    },
  );
  return client.start().catch((error) => {
    vscode.window.showErrorMessage(
      `Could not start the Vigil language server (\`${command} lsp\`): ${error.message}. ` +
        "Install Vigil (https://vigil-lang.github.io) or set `vigil.server.path`.",
    );
  });
}

// a command of the server on the document of the active editor
function onActive(command) {
  return async () => {
    const editor = vscode.window.activeTextEditor;
    if (!client || !editor || editor.document.languageId !== "vigil") return;
    await client.sendRequest("workspace/executeCommand", {
      command,
      arguments: [editor.document.uri.toString()],
    });
  };
}

async function activate(context) {
  context.subscriptions.push(
    vscode.commands.registerCommand("vigil.buildCurrent", onActive("vigil.build")),
    vscode.commands.registerCommand("vigil.showIrCurrent", onActive("vigil.showIr")),
    vscode.commands.registerCommand("vigil.restartServer", async () => {
      if (client) await client.stop();
      await start(context);
    }),
    vscode.workspace.onDidChangeConfiguration(async (event) => {
      if (event.affectsConfiguration("vigil.server.path")) {
        if (client) await client.stop();
        await start(context);
      }
    }),
  );
  await start(context);
}

function deactivate() {
  return client ? client.stop() : undefined;
}

module.exports = { activate, deactivate };
