#!/bin/bash
# HD-SLAB45: after post45.sh (PID $1), the float mirror with the pair function's scalar mass set to the exact
# mirror's (tf_order2m.py's P = 64 radii), on the per-slab cells: does it reproduce the exact mirror?
tail --pid=$1 -f /dev/null
export XDG_RUNTIME_DIR=/run/user/1004 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1004/bus OMP_NUM_THREADS=1
O=$HOME/kam-data/hd11964/hd-layer; V=$O/slab45/var
cd /home/scott/KAM-dev-worktrees/hd-layer
RUN="systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 nice -n 10"
for cm in "49 3.26e-14" "42 7.25e-14" "46 9.83e-14" "0 2.11e-14" "36 5.57e-14"; do
  set -- $cm; c=$1; m=$2
  G=$O/gen-c$c.json.gz; [ $c = 46 ] && G=$HOME/kam-data/hd11964/prod2/generators-fit-c46-rot.json.gz
  scripts/packed_tf/anon_gate.sh
  $RUN python3 -I applications/hd11964/scripts/tf_order2float.py $O/chart-c$c.json $G $V/fm-c$c.json --fwd-slow \
      --f-mass=$m > $V/fm-c$c.log 2>&1
  echo "fm c$c exit $? $(date -u +%H:%M)"
done
echo FM-DONE
