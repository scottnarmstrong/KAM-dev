#!/bin/bash
# HD-SLAB45: the float majorant mirror (forward mode) on all cells of slabs 4-5 and on their planet-b-halved sub-cells,
# serially; chart (tf_cell), generators (kamx-hd11964's prod2_hp.py, read-only copy), mirror; systemd-run 8 GB, OMP 1.
export XDG_RUNTIME_DIR=/run/user/1004 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1004/bus OMP_NUM_THREADS=1
S=/tmp/claude-1004/-home-scott-KAM-dev-worktrees-hd-layer/a2882637-8baa-49c7-9042-7dab247af6f5/scratchpad
D=$S/p2/applications/hd11964; PL=$D/validation/cover2-plan-k0.2-d2e-3.json; SP=$S/subplan45.json
O=$HOME/kam-data/hd11964/hd-layer; mkdir -p $O/slab45
cd /home/scott/KAM-dev-worktrees/hd-layer
RUN="systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 nice -n 10"
one() {  # tag plan cell kc kb nc nb gen
  tag=$1; plan=$2; c=$3; kc=$4; kb=$5; nc=$6; nb=$7; G=$8
  scripts/packed_tf/anon_gate.sh
  [ -f $O/slab45/chart-$tag.json ] || $RUN python3 -I applications/hd11964/scripts/tf_cell.py $O/slab45/chart-$tag.json \
      --plan=$plan --cell=$c --R0=64/49 --Kc=$kc --Kb=$kb --Nc=$nc --Nb=$nb > $O/slab45/chart-$tag.log 2>&1
  if [ ! -f $G ]; then
    ( cd $D/scripts && /usr/bin/time -v $RUN python3 -I prod2_hp.py --out=$G --plan=$plan --cell=$c ) > $O/slab45/gen-$tag.log 2>&1
  fi
  $RUN python3 -I applications/hd11964/scripts/tf_order2float.py $O/slab45/chart-$tag.json $G \
      $O/slab45/ff-$tag.json --fwd-slow > $O/slab45/ff-$tag.log 2>&1
  echo "$tag exit $? $(date -u +%H:%M)"
}
for c in 43 44 45 47 48; do
  if [ $c -le 45 ]; then g="122 26 368 80"; else g="165 21 496 64"; fi
  one c$c $PL $c $g $O/gen-c$c.json.gz
done
for k in $(seq 0 27); do
  p=$((42 + k / 4))
  if [ $p -le 45 ]; then g="122 26 368 80"; else g="165 21 496 64"; fi
  one s$k $SP $k $g $O/slab45/gen-s$k.json.gz
done
echo CHAIN-DONE
