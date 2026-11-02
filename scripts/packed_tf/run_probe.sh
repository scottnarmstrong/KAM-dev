#!/bin/bash
# HD-LAYER: run ONE generated Lean probe alone in a memory-capped scope and record its costs (as
# scripts/packed/run_probe.sh): LOGDIR/<name>.out (Lean output, with the profiler's
# `type checking took ...`) and LOGDIR/<name>.cost (wall, user, sys, max RSS, the cgroup charge
# sampled every 0.2 s, the OOM-kill count, the exit code). Waits while the user's anonymous memory
# exceeds 20 GB. One Lean process at a time, niced, LEAN_NUM_THREADS=1.
# Usage: run_probe.sh CAP FILE LOGDIR      (CAP e.g. 4G)
cap=$1; f=$2; logdir=$3
name=$(basename "$f" .lean)
mkdir -p "$logdir"
cd "$(dirname "$0")/../.." || exit 2
scripts/packed_tf/anon_gate.sh
LEAN_NUM_THREADS=1 scripts/packed_tf/capped.sh "$cap" "$logdir/$name.info" \
  /usr/bin/time -f "wall_s %e\nuser_s %U\nsys_s %S\nmaxrss_kb %M\nexit %x" \
  nice -n 5 lake env lean "$f" > "$logdir/$name.out" 2> "$logdir/$name.cost"
cat "$logdir/$name.info" >> "$logdir/$name.cost"
tc=$(grep -o "type checking took [0-9.]*m\?s" "$logdir/$name.out" | tail -1)
err=$(grep -c "error" "$logdir/$name.out")
echo "$name: $(tr '\n' ' ' < "$logdir/$name.cost") | $tc | errors $err"
