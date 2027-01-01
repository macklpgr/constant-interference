#!/bin/sh
set -eu
case ${1-} in
  /*) packages=$1 ;;
  *) echo "Usage: ./replay.sh /absolute/path/to/.lake/packages" >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
if [ ! -x "$lean" ] || [ ! -r "$packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.olean" ]; then
  echo "Expected Lean 4.37.1 and built mathlib packages. See README.md." >&2
  exit 1
fi
build=$(mktemp -d ./.replay.XXXXXXXX)
trap 'rm -rf "$build"' EXIT
LEAN_PATH=$build
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH
# Respect a runner that already starts at nice 10.
set -- "$lean" -j1
if ! (command -v python3 >/dev/null && python3 -c 'import os, sys; sys.exit(os.getpriority(os.PRIO_PROCESS, 0) < 10)'); then
  set -- nice -n 10 "$@"
fi
"$@" --version
for name in Channel Progression Pairing Tables SmallBox Encoding Quotients Reduction; do
  echo "Checking $name.lean"
  "$@" -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
done
