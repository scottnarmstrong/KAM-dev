#!/bin/bash
# LG00-CERT: build generated modules in batches of $BATCH targets (lake runs one batch's independent targets in
# parallel, so at most $BATCH Lean processes at once).  Usage: build_batches.sh LOG MODULE...
log=$1; shift
BATCH=${BATCH:-6}
cd "$(dirname "$0")/../../.." || exit 2
: > "$log"
mods=("$@")
for ((i = 0; i < ${#mods[@]}; i += BATCH)); do
  nice -n 10 lake build "${mods[@]:i:BATCH}" >> "$log" 2>&1 || { echo "FAILED batch at $i" >> "$log"; exit 1; }
done
echo "ALL OK" >> "$log"
