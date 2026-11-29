#!/bin/sh
# From the root of the extracted archive.
set -eu
py=${PYTHON:-python3}
s=angular-order
f=fine-seed
c=continuous-score
"$py" "$f/seed.py" four-clip/lower.tsv 1024 64 "$f/inner-combined.tsv" "$f/seed-combined.bin"
c++ -O3 -std=c++17 "$s/onset.cpp" -o "$s/onset"
"$s/onset" "$f/seed-combined.bin" "$f/outer-combined.tsv" "$f/cuts-combined.txt" "$s/exclusion.bin" > "$s/reference-projection.txt"
cmp "$f/projection-combined.txt" "$s/reference-projection.txt"
c++ -O3 -std=c++17 "$s/native.cpp" -o "$s/native"
"$s/native" "$s/exclusion.bin" "$s/native.tsv"
"$py" "$s/quarters.py"
"$py" "$s/assemble.py"
(cd "$s" && shasum -a 256 -c SHA256.txt)
"$py" "$s/verify_geometry.py"
c++ -O3 -std=c++17 "$s/histogram.cpp" -o "$s/histogram"
"$s/histogram" "$c/guarded.tsv" "$s/marginal.txt" 6144 4096 4096 -64 30 192 128 1 "$c/guarded-mask.tsv" > "$s/hist.txt"
"$py" "$c/independent.py" "$c/guarded.tsv" "$s/marginal.txt" "$s/hist.txt" 6144 4096 4096 -64 30 1 "$c/guarded-mask.tsv"
for pair in '9 10971' '10 12317'; do
    set -- $pair
    "$py" "$s/coefficient.py" "$1" "$2" > "$s/rebuilt-$1.txt"
    cmp "$s/final-$1.txt" "$s/rebuilt-$1.txt"
    "$py" "$c/decimal_check.py" "$s/hist.txt" "$1" "$2"
done
"$py" "$c/geometry_checks.py"
