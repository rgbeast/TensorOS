#!/bin/sh
# Produce the manuscript and a matching line-number index without network access.
set -eu
cd "$(dirname "$0")/.."
mkdir -p .work/paper
cd .work/paper
export TMPDIR="$PWD" TMP="$PWD" TEMP="$PWD" TEXMFOUTPUT="$PWD" TEXMFVAR="$PWD/texmf-var"
export TEXINPUTS="../../paper:" PYTHONDONTWRITEBYTECODE=1 XDG_CACHE_HOME="$PWD/cache"
export TZ=UTC SOURCE_DATE_EPOCH=1798588800 FORCE_SOURCE_DATE=1
python3 -B ../../paper/references.py .
for n in 1 2 3; do
    if ! xelatex -interaction=nonstopmode -halt-on-error -no-shell-escape -file-line-error \
        -jobname=paper ../../paper/main.tex >"pass$n.txt" 2>&1; then
        tail -45 "pass$n.txt" >&2
        exit 1
    fi
done
if grep -E -i 'undefined|multiply defined|overfull|missing character|ignored error|warning|rerun to get' pass3.txt; then
    echo "Check .work/paper/pass3.txt before publishing." >&2
    exit 1
fi
cp paper.pdf ../../paper.pdf
cp map.md ../../paper/map.md
echo "Generated paper.pdf and paper/map.md."
