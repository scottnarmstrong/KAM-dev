#!/bin/bash
# Run only a single immutable proposal batch, correction or terminal check.
set -euo pipefail
[[ "$#" == 10 ]]
program=$1
tools=$2
out=$3
key=$4
group=$5
full=$6
action=$7
step=$8
offset=$9
count=${10}
: "${SLURM_ARRAY_TASK_ID:?expected a Slurm array}"
[[ "$SLURM_ARRAY_TASK_ID" =~ ^[0-9]+$ ]]
(( SLURM_ARRAY_TASK_ID >= 0 && SLURM_ARRAY_TASK_ID < count ))
opts=()
if [[ "$full" == 1 ]]; then
    opts+=(--full-degree)
fi
if [[ "$action" == job ]]; then
    opts+=(--id "$((offset + SLURM_ARRAY_TASK_ID))")
else
    (( SLURM_ARRAY_TASK_ID == 0 && offset == 0 ))
fi
exec python3 -I "$program" "$action" --out "$out" --tools "$tools" --expect "$key" \
    --pass "$step" --group "$group" "${opts[@]}"
