#!/bin/bash
# Called by the generated Slurm arrays. Use the same mounted checkout and Lean installation.
set -euo pipefail
program=$1
run=$2
key=$3
stage=$4
offset=$5
jobs=$6
group=$7
final=$8
: "${SLURM_ARRAY_TASK_ID:?expected a Slurm array}"
[[ "$(<"$run/id")" == "$key" ]]
[[ "$SLURM_ARRAY_TASK_ID" =~ ^[0-9]+$ ]]
lo=$((offset + SLURM_ARRAY_TASK_ID * group))
hi=$((lo + group))
(( 0 <= lo && lo < jobs ))
export LEAN_NUM_THREADS=1
for ((slot=lo; slot<hi && slot<jobs; slot++)); do
    python3 -I "$program" job --out "$run" --stage "$stage" --id "$slot"
done
if [[ "$final" == 1 ]]; then
    python3 -I "$program" audit --out "$run"
fi
