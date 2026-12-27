#!/bin/sh
# The VS Code extension in VSCodium (or VS Code), against the language
# server, under a virtual display:
#
#   editors/tests/vscode.sh [VIGIL]
#
# Needs `codium` (or `code`) and `xvfb-run`; with Nix:
#   nix shell nixpkgs#vscodium nixpkgs#xvfb-run -c editors/tests/vscode.sh
set -u
here=$(cd "$(dirname "$0")" && pwd)
editors=$(dirname "$here")
vigil=${1:-vigil}
vigil=$(command -v "$vigil") || { echo "no vigil binary"; exit 1; }
vigil=$(cd "$(dirname "$vigil")" && pwd)/$(basename "$vigil")
# the Electron executable itself: the `codium`/`code` launchers start the
# editor in the background and return at once. VSCODE_BIN chooses it.
if [ -n "${VSCODE_BIN:-}" ]; then
  editor=$VSCODE_BIN
else
  launcher=$(command -v codium || command -v code) || { echo "no codium or code"; exit 1; }
  launcher=$(readlink -f "$launcher")
  editor=
  for candidate in "$(dirname "$launcher")/../lib/vscode/codium" "$(dirname "$launcher")/../lib/vscode/code" \
    "$(dirname "$launcher")/../codium" "$(dirname "$launcher")/../code"; do
    if [ -x "$candidate" ] && [ -f "$candidate" ] && ! head -c 2 "$candidate" | grep -q '#!'; then
      editor=$candidate
      break
    fi
  done
  [ -n "$editor" ] || { echo "no Electron executable next to $launcher; set VSCODE_BIN"; exit 1; }
fi
[ -d "$editors/vscode/node_modules" ] || { echo "run npm install in editors/vscode first"; exit 1; }
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT INT TERM
cp "$here/sample.vg" "$here/ok.vg" "$scratch/"
export XDG_CACHE_HOME="$scratch/cache"
mkdir -p "$scratch/user/User"
printf '{ "vigil.server.path": "%s" }\n' "$vigil" > "$scratch/user/User/settings.json"
echo "== vscode ($editor)"
VIGIL_TEST_FILE="$scratch/sample.vg" VIGIL_TEST_OK="$scratch/ok.vg" VIGIL_TEST_OUT="$scratch/out" \
  env -u WAYLAND_DISPLAY -u XDG_SESSION_TYPE xvfb-run -a "$editor" --ozone-platform=x11 --no-sandbox --disable-gpu --disable-workspace-trust \
  --user-data-dir "$scratch/user" --extensions-dir "$scratch/extensions" \
  --extensionDevelopmentPath="$editors/vscode" --extensionTestsPath="$here/vscode/index.js" \
  "$scratch" >"$scratch/log" 2>&1
if [ ! -f "$scratch/out" ]; then
  echo "FAIL the test did not run"
  grep -v "is not in the list of known options" "$scratch/log" | tail -40
  exit 1
fi
cat "$scratch/out"
! grep -q '^FAIL' "$scratch/out"
