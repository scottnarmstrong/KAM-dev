#!/bin/bash
# HD-LAYER-PIECES: wait while the user's anonymous memory exceeds 20 GB: the user slice's `anon` (cgroup), or, without
# a user manager, the sum of RssAnon over the user's processes.
uid=$(id -u)
anon() {
  local f=/sys/fs/cgroup/user.slice/user-$uid.slice/memory.stat
  if [ -r "$f" ]; then awk '/^anon /{print $2}' "$f"
  else awk -v u="$uid" '/^Uid:/{x=$2} /^RssAnon:/{if (x == u) s += $2} END{print s * 1024}' /proc/[0-9]*/status 2>/dev/null
  fi
}
while [ "$(anon)" -gt 21474836480 ]; do sleep 30; done
