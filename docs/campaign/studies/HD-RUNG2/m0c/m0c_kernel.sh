#!/bin/bash
# HD-RUNG2 M0c (cost side): cell #28's pair-function production tree at P = 96 (lb 102, 288-bit slots), a subset of
# its modules built one at a time under the 4 GB cap, against the 224-bit P = 64 receipts of the same modules.
# Waits for PID $1 (the rounding-variant mirror runs) first.
[ -n "$1" ] && tail --pid=$1 -f /dev/null
export XDG_RUNTIME_DIR=/run/user/1004 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1004/bus OMP_NUM_THREADS=1
O=$HOME/kam-data/hd11964/hd-layer; V=$HOME/kam-data/hd11964/hd-rung2/m0c; T=$V/prod-c28-p96
cd /home/scott/KAM-dev-worktrees/hd-layer
scripts/packed_tf/anon_gate.sh
/usr/bin/time -v systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 nice -n 10 python3 -I \
  scripts/packed_tf/production.py $O/chart-c28.json $T --name=C28 --P=96 --lb=102 --width=288 > $V/prod-c28-p96.log 2>&1
echo "production exit $? $(date -u +%H:%M)"
cp $T/modules.txt $T/modules-full.txt
{ echo HDProd.C28.Book; for m in dx dx2 xS ss; do echo HDProd.C28.D.$m; done
  for k in 0 1 2 3 4 5 6 7 8 9; do echo HDProd.C28.P.coef_dx2_$k; done
  for k in 0 1 2 3 4 5 6 7 8 9; do echo HDProd.C28.P.coef_ss_$k; done; } > $T/modules.txt
scripts/packed_tf/build_prod.sh $T 4G > $V/build-c28-p96.log 2>&1
echo "build exit $? $(date -u +%H:%M)"
echo M0C-KERNEL-DONE
