#!/bin/bash
# LG00-CERT: run one kernel probe/shard build alone in a memory-capped scope and report its costs
# (SO-CSPLIT-GATE's run_probe.sh pattern).  Usage: run_probe.sh CAP LOG MODULE [MODULE...]
# (CAP in GiB, or with a unit: 5900M)
cap=$1; log=$2; shift 2
cd "$(dirname "$0")/../../../applications/lg00" || exit 2   # the package (D51)
case $cap in *[KMG]) mm=$cap;; *) mm=${cap}G;; esac
systemd-run --user --scope -q -p MemoryMax=$mm -p MemorySwapMax=0 bash -c '
  cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
  ( pk=0; while true; do c=$(cat $cg/memory.current 2>/dev/null || echo 0); [ "$c" -gt "$pk" ] && pk=$c;
      echo $pk > "'"$log"'.peak"; sleep 0.5; done ) &
  smp=$!
  LEAN_NUM_THREADS=1 /usr/bin/time -v nice -n 10 lake build "$@" > "'"$log"'" 2>&1
  rc=$?
  kill $smp 2>/dev/null
  echo "cgroup_sampled_peak_bytes $(cat "'"$log"'.peak")" >> "'"$log"'"; rm -f "'"$log"'.peak"
  echo "exit $rc" >> "'"$log"'"
  echo "cgroup_peak_bytes $(cat $cg/memory.peak 2>/dev/null)" >> "'"$log"'"
  echo "cgroup_events $(tr "\n" " " < $cg/memory.events 2>/dev/null)" >> "'"$log"'"
' _ "$@"
grep -E "Built|error|exit |Elapsed|Maximum resident|User time|cgroup_" "$log" | tail -12
