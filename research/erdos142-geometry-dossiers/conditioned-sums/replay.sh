#!/bin/sh
set -eu
py=${PYTHON:-python3}
s=conditioned-sums
a=angular-order
c=continuous-score
if [ ! -f "$a/exclusion.bin" ] || [ ! -f "$a/native.tsv" ] || [ ! -f "$a/marginal.txt" ]; then
    sh "$a/replay.sh"
fi
c++ -O3 -std=c++17 "$s/conditional.cpp" -o "$s/conditional"
"$py" "$s/check_ntt.py"
"$py" "$s/verify.py" 128 0 48
"$py" "$s/assemble.py" "$s/choices-128-0-48.tsv"
(cd "$s" && shasum -a 256 -c SHA256.txt)
"$a/histogram" "$c/guarded.tsv" "$s/marginal.txt" 6144 4096 4096 -64 30 192 128 1 "$c/guarded-mask.tsv" > "$s/hist.txt"
"$py" "$c/independent.py" "$c/guarded.tsv" "$s/marginal.txt" "$s/hist.txt" 6144 4096 4096 -64 30 1 "$c/guarded-mask.tsv"
for pair in '10 12311' '9 10965'; do
    set -- $pair
    "$py" "$s/coefficient.py" "$1" "$2" > "$s/rebuilt-$1.txt"
    cmp "$s/base-$1.txt" "$s/rebuilt-$1.txt"
    "$py" "$c/decimal_check.py" "$s/hist.txt" "$1" "$2"
done
