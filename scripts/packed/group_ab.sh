#!/bin/bash
# V2-PACKED-GROUP (untrusted tooling): the same-period A/B of the grouping on T''s Full chain (STAGE=Low: the Low
# chain; its third group has six blocks). Three groups of eight blocks, each built as one grouped module (library
# LG00PG, Elab.async false) and as single modules (library LG00P), in one interleaved queue of up to J = 3
# processes (run_gated.sh: 4G each, the anon gate, DEADLINE), so both sides share the machine's load. ROUNDS rounds
# (default 2); the probes' build outputs are removed before each round.
cd /home/scott/KAM-dev-worktrees/v2-packed
PK=.lake/v2-packed-prod/pkg; L=.lake/v2-packed-prod/logs
export DEADLINE=${DEADLINE-1793593800}
J=${J:-3}
ST=${STAGE:-Full}; X=$([ "$ST" = Full ] || echo _low)
python3 -I scripts/packed/group_ab_gen.py $PK --stage=$ST > $L/group_ab${X}_list.txt
for r in $(seq 1 ${ROUNDS:-2}); do
  rm -rf $PK/.lake/build/lib/lean/LG00P/FC $PK/.lake/build/lib/lean/LG00PG/FC $PK/.lake/build/ir/LG00P/FC \
    $PK/.lake/build/ir/LG00PG/FC
  if [ $((r % 2)) -eq 1 ]; then cat $L/group_ab${X}_list.txt; else tac $L/group_ab${X}_list.txt; fi \
    | xargs -r -P $J -I{} bash scripts/packed/run_gated.sh 4G $PK {} $L/group_ab${X}_r$r \
    || { echo "STOP: round $r"; exit 1; }
done
echo "GROUP-AB DONE $ST $(date -u +%T)"
