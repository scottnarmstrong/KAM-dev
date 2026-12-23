#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
mkdir -p build
name=$1
for rep in 1 2; do
  nice -n 19 pdflatex -halt-on-error -file-line-error -interaction=batchmode -output-directory=build "$name.tex" > "build/$name.outlog" 2>&1 || { tail -30 "build/$name.log";exit 1; }
done
grep -E 'Warning|Overfull|Underfull|^Output written' "build/$name.log" || true
cp "build/$name.pdf" .
