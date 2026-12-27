#!/bin/sh
# The editor integrations against the language server, in scratch
# directories (the user's configuration is not read or changed):
#
#   editors/tests/run.sh [VIGIL]     # VIGIL: the vigil binary to test
#
# Runs the Neovim and Emacs tests when `nvim` and `emacs` are installed, and
# checks that the VS Code extension's JSON files parse. Exits with 1 if a
# test fails.
set -u
here=$(cd "$(dirname "$0")" && pwd)
editors=$(dirname "$here")
vigil=${1:-vigil}
vigil=$(command -v "$vigil") || { echo "no vigil binary"; exit 1; }
vigil=$(cd "$(dirname "$vigil")" && pwd)/$(basename "$vigil")
bin=$(mktemp -d)
trap 'rm -rf "$bin" "$scratch"' EXIT INT TERM
ln -s "$vigil" "$bin/vigil"
PATH="$bin:$PATH"
scratch=$(mktemp -d)
cp "$here/sample.vg" "$here/ok.vg" "$scratch/"
status=0
# the server writes its cache (a copy of the standard library, the IR it
# shows) here rather than in the user's
export XDG_CACHE_HOME="$scratch/cache"

if command -v nvim >/dev/null 2>&1; then
  echo "== neovim ($(nvim --version | head -1))"
  export XDG_DATA_HOME="$scratch/nvim-data" XDG_CONFIG_HOME="$scratch/nvim-config" \
    XDG_STATE_HOME="$scratch/nvim-state"
  # the data directory as Neovim sees it: it follows NVIM_APPNAME
  data=$(nvim --headless -u NONE -c 'lua io.stdout:write(vim.fn.stdpath("data"))' -c 'qa!')
  mkdir -p "$data/site/pack/vigil/start"
  cp -R "$editors/nvim" "$data/site/pack/vigil/start/vigil"
  VIGIL_TEST_FILE="$scratch/sample.vg" VIGIL_TEST_OK="$scratch/ok.vg" nvim --headless -u NORC -c "luafile $here/nvim.lua" || status=1
  unset XDG_DATA_HOME XDG_CONFIG_HOME XDG_STATE_HOME
else
  echo "== neovim: not installed, skipped"
fi

if command -v emacs >/dev/null 2>&1; then
  echo "== emacs ($(emacs --version | head -1))"
  home="$scratch/emacs.d"
  mkdir -p "$home"
  emacs -Q --batch --eval "(progn (setq package-user-dir \"$home/elpa\") (require 'package) (package-initialize) (package-install-file \"$editors/emacs/vigil-mode.el\"))" \
    >/dev/null 2>&1 || { echo "FAIL package-install-file"; status=1; }
  out=$(emacs -Q --batch --eval "(setq package-user-dir \"$home/elpa\")" -l "$here/emacs.el" \
    "$scratch/sample.vg" "$scratch/ok.vg" 2>&1)
  code=$?
  printf '%s\n' "$out" | grep -E '^(ok|FAIL|     )'
  [ "$code" = 0 ] || status=1
else
  echo "== emacs: not installed, skipped"
fi

echo "== vscode: the JSON files parse"
for f in package.json language-configuration.json syntaxes/vigil.tmLanguage.json; do
  if python3 -m json.tool "$editors/vscode/$f" >/dev/null 2>&1; then
    echo "ok   $f"
  else
    echo "FAIL $f"
    status=1
  fi
done
exit $status
