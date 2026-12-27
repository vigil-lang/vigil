//! the highlighting of the editor integrations (`editors/`) knows every
//! keyword of the lexer: adding a keyword to Vigil without adding it to the
//! grammars fails here.

use std::path::Path;

fn read(relative: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../editors")
        .join(relative);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// is `word` in `text` as a whole word?
fn has_word(text: &str, word: &str) -> bool {
    text.match_indices(word).any(|(i, _)| {
        let before = text[..i].chars().next_back();
        let after = text[i + word.len()..].chars().next();
        let boundary = |c: Option<char>| c.is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_');
        boundary(before) && boundary(after)
    })
}

#[test]
fn grammars_know_every_keyword() {
    let grammars = [
        (
            "vscode/syntaxes/vigil.tmLanguage.json",
            read("vscode/syntaxes/vigil.tmLanguage.json"),
        ),
        ("nvim/syntax/vigil.vim", read("nvim/syntax/vigil.vim")),
        ("emacs/vigil-mode.el", read("emacs/vigil-mode.el")),
    ];
    let mut missing = Vec::new();
    for keyword in vigil_syntax::SyntaxKind::keywords() {
        for (name, text) in &grammars {
            if !has_word(text, keyword) {
                missing.push(format!("`{keyword}` in {name}"));
            }
        }
    }
    assert!(
        missing.is_empty(),
        "missing keywords: {}",
        missing.join(", ")
    );
}

#[test]
fn versions_follow_the_compiler() {
    let version = env!("CARGO_PKG_VERSION");
    let package = read("vscode/package.json");
    assert!(
        package.contains(&format!("\"version\": \"{version}\"")),
        "editors/vscode/package.json is not at version {version}"
    );
    let mode = read("emacs/vigil-mode.el");
    assert!(
        mode.contains(&format!(";; Version: {version}")),
        "editors/emacs/vigil-mode.el is not at version {version}"
    );
}
