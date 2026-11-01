#!/bin/bash
# Merge the packed environment's LG00 build tree (lg00-packed) into the overlay as symlinks, file by
# file, without touching modules the overlay already has (reused from lg00-app or compiled here):
# plain `lean` takes every `LG00.*` module from the first search root containing `LG00/`.
. "$(dirname "$0")/env.sh"
src=$LG00_PKG/.lake/build/lib/lean/LG00
n=0
while IFS= read -r -d '' f; do
  rel=${f#$src/}
  dst=$CF/olean/LG00/$rel
  [ -e "$dst" ] || [ -L "$dst" ] && continue
  mkdir -p "$(dirname "$dst")"
  ln -s "$f" "$dst"; n=$((n+1))
done < <(find "$src" -type f \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' -o -name '*.ilean' \) -print0)
echo "overlay: linked $n files from $src"
