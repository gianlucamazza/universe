#!/usr/bin/env bash
# Build in a new directory. No repository outputs are overwritten.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
echo "Build directory $out"
export SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1 TZ=UTC
for d in overview arithmetic-attainment recovery-objectivity minimum-joint-affinity; do
  mkdir "$out/$d"
  cp universe.sty "$d"/figure{,-it}.tex "$out/$d/"
  for f in main brief; do
    sed 's@../universe.sty@universe.sty@g' "$d/$f.tex" > "$out/$d/$f.tex"
  done
  (
    cd "$out/$d"
    for f in main brief; do
      for pass in 1 2 3; do
        pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$f.tex" > "$f.build"
      done
      if grep -E '^!|Overfull|undefined references|Missing character|Rerun to get' "$f.log"; then exit 1; fi
      pdfinfo "$f.pdf" | grep '^Pages'
    done
    test "$(pdfinfo brief.pdf | awk '/^Pages/{print $2}')" = 2
    touch -d "@$SOURCE_DATE_EPOCH" main.tex universe.sty figure.tex
    zip -Xq "../$d-source.zip" main.tex universe.sty figure.tex
    sha256sum main.pdf brief.pdf "../$d-source.zip" > SHA256SUMS
  )
done
cp index.html "$out/"
echo "Local review only. No deposit made."
