#!/bin/bash
# LG00-CERT: probe modules one at a time (run_probe.sh, memory cap CAP GB) and append one ledger row per module:
# module, user s, system s, wall, max RSS (kB), cgroup peak (bytes), exit.  Usage: probe_seq.sh CAP LOGDIR MODULE...
cap=$1; dir=$2; shift 2
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$dir"
for m in "$@"; do
  free=$(df -BG --output=avail / | tail -1 | tr -dc 0-9)
  if [ "$free" -lt 30 ]; then echo "LG00-CERT BLOCKED disk ($free GB free)"; exit 3; fi
  while [ "$(cat /sys/fs/cgroup/user.slice/user-1004.slice/memory.current)" -gt 22000000000 ]; do sleep 20; done
  log="$dir/$m.log"
  "$here/run_probe.sh" "$cap" "$log" "$m" > /dev/null
  u=$(grep -m1 "User time" "$log" | awk '{print $NF}'); s=$(grep -m1 "System time" "$log" | awk '{print $NF}')
  w=$(grep -m1 "Elapsed" "$log" | awk '{print $NF}'); r=$(grep -m1 "Maximum resident" "$log" | awk '{print $NF}')
  p=$(grep -m1 "cgroup_sampled_peak" "$log" | awk '{print $NF}'); e=$(grep -m1 "^exit" "$log" | awk '{print $NF}')
  printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\n" "$m" "$u" "$s" "$w" "$r" "$p" "$e" | tee -a "$dir/ledger.tsv"
done
