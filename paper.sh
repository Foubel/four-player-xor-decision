#!/usr/bin/env bash
set -euo pipefail
export SOURCE_DATE_EPOCH=1797901200
out="$PWD/article/Decision4.pdf"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp article/Decision4.tex "$tmp/"
(
  cd "$tmp"
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Decision4.tex > run.log || { tail -40 run.log; exit 1; }
  done
  if grep -Ei 'undefined (references|citations)|Overfull|Rerun to get' Decision4.log; then exit 1; fi
  cp Decision4.pdf "$out"
  tail -2 run.log
)
