#!/bin/bash
# LG00-RELEASE: the from-scratch build of the release package `applications/lg00` (its own modules; the core is the
# worktree's, seeded from the integration branch's build, never rebuilt from scratch), ONE Lean process at a time
# (`run_packed.py`: one `lake build <module>` per module, dependencies first, ledger, resumable):
#   1. `LG00.JetBridge`'s imports at 4 GB; 2. `LG00.JetBridge` alone at 7152M while the user's anon memory is below
#   12 GB (the orchestrator's standing exception: `lg00Ham_jet` charges ~6 GB); 3. the rest of the root's closure at
#   4 GB (the three 6 GB ball chunks are split, `scripts/release/gen_lg00_release.py`).
# Usage: build_lg00_release.sh [LOGDIR]     (RUN_DEADLINE, epoch seconds, in the environment: no Lean start after it)
set -u
R=$(cd "$(dirname "$0")/../.." && pwd)
L=${1:-$HOME/kam-data/lg00-release/build}
st=/sys/fs/cgroup/user.slice/user-$(id -u).slice/memory.stat
cd "$R" || exit 2
# the package reuses the core's dependencies (as on lg00-app): without this link Lake clones and rebuilds Mathlib
P=applications/lg00/.lake/packages
if [ ! -L "$P" ]; then
  [ -e "$P" ] && { echo "STOP: $P is not the link to ../../../.lake/packages"; exit 2; }
  mkdir -p applications/lg00/.lake && ln -s ../../../.lake/packages "$P"
fi
python3 -I scripts/packed/run_packed.py "$L" 4G --pkg applications/lg00 LG00.Ham LG00.Jet || exit 1
until [ "$(awk '$1 == "anon" {print $2}' "$st")" -lt 12000000000 ]; do sleep 30; done
python3 -I scripts/packed/run_packed.py "$L" 7152M --anon-gb 12 --pkg applications/lg00 LG00.JetBridge || exit 1
python3 -I scripts/packed/run_packed.py "$L" 4G --pkg applications/lg00 LG00
