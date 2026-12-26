#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]; then
  lake exe cache get
fi
lake build
lake env lean Check.lean
lake env lean --run Replay.lean
