#!/bin/bash
# Check one of the selected leaves in the real proof directory.
set -euo pipefail
program=$1
run=$2
key=$3
shift 3
slots=("$@")
: "${SLURM_ARRAY_TASK_ID:?expected a Slurm array}"
[[ "$(<"$run/id")" == "$key" ]]
[[ "$SLURM_ARRAY_TASK_ID" =~ ^(0|[1-9][0-9]{0,2})$ ]]
(( SLURM_ARRAY_TASK_ID < ${#slots[@]} ))
slot=${slots[SLURM_ARRAY_TASK_ID]}
[[ "$slot" =~ ^[0-9]+$ ]]
export LEAN_NUM_THREADS=1
exec python3 -I "$program" job --out "$run" --stage 0 --id "$slot"
