#!/bin/bash
# The second fresh-clone build check of the LG00 public repository (after REVIEW-LG00-PUBLIC-1): every module of the
# package and of the KAM-dev modules it imports (Mathlib from its cache), one `lake build <module>` per module, two
# Lean processes at a time (4G each; a new one starts only while user anon < 18 GB), LG00.JetBridge alone at 7152M
# while anon < 12 GB. Resumable (the ledger skips passed modules).
export XDG_RUNTIME_DIR=/run/user/$(id -u); export DBUS_SESSION_BUS_ADDRESS=unix:path=$XDG_RUNTIME_DIR/bus
R=/home/scott/KAM-dev-worktrees/lg00-release-b/scripts/packed/run_packed.py
C=/home/scott/kam-data/lg00-repo-check2/clone; L=/home/scott/kam-data/lg00-repo-check2/build
A="--pkg $C --src-root $C/.lake/packages/kam --local KAM --fresh"
P="--jobs 2 --anon-gb 18"
st=/sys/fs/cgroup/user.slice/user-$(id -u).slice/memory.stat
cd $C || exit 2
python3 -I $R $L 4G $A $P LG00.Ham LG00.Jet KAM.Certificate.Expr.Diff KAM.CertificateSharp.Kernel.SegDefs || exit 1
until [ "$(awk '$1 == "anon" {print $2}' $st)" -lt 12000000000 ]; do sleep 30; done
python3 -I $R $L 7152M --anon-gb 12 $A LG00.JetBridge || exit 1
python3 -I $R $L 4G $A $P LG00 || exit 1
python3 -I $R $L 4G $A $P LG00Audit
