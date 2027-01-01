#!/bin/sh
# Check the local sources in dependency order, using only existing packages.
set -eu
cd "$(dirname "$0")"
packages=${1:?Pass the absolute path to the built .lake/packages directory}
case "$packages" in
  /*) ;;
  *) echo "Expected an absolute packages path." >&2; exit 1 ;;
esac
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
if [ ! -x "$lean" ] || [ ! -r "$packages/mathlib/.lake/build/lib/lean/Mathlib/Data/ZMod/Basic.olean" ]; then
  echo "Expected Lean 4.37.1 and built mathlib packages. See README.md." >&2
  exit 1
fi
version=$(nice -n 10 "$lean" --version)
echo "$version"
case "$version" in
  "Lean (version 4.37.1,"*) ;;
  *) echo "Expected Lean 4.37.1." >&2; exit 1 ;;
esac
build=$(mktemp -d ./.replay.XXXXXXXX)
trap 'rm -r "$build"' EXIT
trap 'exit 1' HUP INT TERM
LEAN_PATH=$build
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH
for mod in Counting Transfer Digits Slopes Mesh Decoder Entropy; do
  echo "Checking $mod.lean"
  nice -n 10 "$lean" -j1 -DwarningAsError=true -o "$build/$mod.olean" "$mod.lean"
done
