# LG00-CONF final assembly: the compile environment (source with `. env.sh`).
# Plain `lean` against the packed route's builds, read only; outputs go to $CF/olean only.
CF=${CF:-/home/scott/KAM-dev-worktrees/lg00-conf/.lake/conf-final}
INT=/home/scott/KAM-dev-worktrees/v2-packed-gen-int          # core of the packed route (kam)
LG00P_PKG=$INT/.lake/lg00p                                   # kam-lg00p (kamx-pk-gen)
LG00_PKG=/home/scott/KAM-dev-worktrees/v2-packed-gen/.lake/lg00-packed   # kam-lg00 mirror
LG00B_BUILD=${LG00B_BUILD:-/home/scott/KAM-dev-worktrees/v2-packed-cons/.lake/v2-packed-bridge/build/lib/lean}  # kamx-pk-cons bridge (plain lean)
APP=/home/scott/KAM-dev-worktrees/lg00-app                   # LG00-T2 sources (read only)
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
LP=$CF/olean
[ -n "$LG00B_BUILD" ] && LP=$LP:$LG00B_BUILD
LP=$LP:$LG00P_PKG/.lake/build/lib/lean:$LG00_PKG/.lake/build/lib/lean:$INT/.lake/build/lib/lean
for p in $INT/.lake/packages/*/; do LP=$LP:${p}.lake/build/lib/lean; done
export LEAN_PATH=$LP
# after a reboot the shell may lack the user bus; systemd-run --user --scope then fails silently
export XDG_RUNTIME_DIR=${XDG_RUNTIME_DIR:-/run/user/1004}
export DBUS_SESSION_BUS_ADDRESS=${DBUS_SESSION_BUS_ADDRESS:-unix:path=/run/user/1004/bus}
