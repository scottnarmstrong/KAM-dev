#!/bin/bash
# V2-PACKED-FIXEDCOST (untrusted tooling): run ONE command in the packed package under a memory-capped scope and record
# its costs, as run_module.sh does for `lake build` (wall, user, sys, max RSS, the cgroup charge sampled every 0.2 s,
# OOM kills, exit). Starts only while the user's anon memory is below ANON_MAX (default 18 GB).
# Usage: fc_meas.sh CAP PKGDIR LOGDIR NAME CMD...      e.g. fc_meas.sh 4G $PK logs/fc imp_jet lake env lean x.lean
cap=$1; pkg=$2; logdir=$3; name=$4; shift 4
mkdir -p "$logdir"; logdir=$(cd "$logdir" && pwd)
st=/sys/fs/cgroup/user.slice/user-$(id -u).slice/memory.stat
while [ "$(awk '$1 == "anon" {print $2}' "$st")" -ge "${ANON_MAX:-18000000000}" ]; do sleep 20; done
cd "$pkg" || exit 2
systemd-run --user --scope -q -p MemoryMax="$cap" -p MemorySwapMax=0 bash -c '
  cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
  name=$1; logdir=$2; shift 2
  pkf="$logdir/$name.peak"
  ( pk=0; while true; do c=$(cat $cg/memory.current 2>/dev/null || echo 0); [ "$c" -gt "$pk" ] && pk=$c;
      echo $pk > "$pkf"; sleep 0.2; done ) &
  smp=$!
  LEAN_NUM_THREADS=1 /usr/bin/time -o "$logdir/$name.cost" \
    -f "wall_s %e\nuser_s %U\nsys_s %S\nmaxrss_kb %M\nexit %x" nice -n 5 "$@" > "$logdir/$name.out" 2>&1
  kill $smp 2>/dev/null
  echo "cgroup_sampled_peak_bytes $(cat "$pkf")" >> "$logdir/$name.cost"; rm -f "$pkf"
  echo "oom_kill $(grep oom_kill $cg/memory.events | awk "{print \$2}")" >> "$logdir/$name.cost"
' _ "$name" "$logdir" "$@"
echo "$name: $(grep -v "^Command" "$logdir/$name.cost" | tr '\n' ' ')"
