#!/bin/sh
set -eu
py=${PYTHON:-python3}
s=terminal-slices
a=angular-order
c=continuous-score
if [ ! -f conditioned-sums/marginal.txt ] || [ ! -f "$a/exclusion.bin" ]; then
    sh conditioned-sums/replay.sh
fi
"$py" "$s/terminal_cut.py"
"$py" "$s/witness.py"
(cd "$s" && shasum -a 256 -c SHA256.txt)
"$a/histogram" "$c/guarded.tsv" "$s/marginal.txt" 6144 4096 4096 -64 30 192 128 1 "$c/guarded-mask.tsv" > "$s/hist.txt"
"$py" "$c/independent.py" "$c/guarded.tsv" "$s/marginal.txt" "$s/hist.txt" 6144 4096 4096 -64 30 1 "$c/guarded-mask.tsv"
for pair in '10 12303' '9 10957'; do
    set -- $pair
    "$py" "$s/coefficient.py" "$1" "$2" > "$s/rebuilt-$1.txt"
    cmp "$s/final-$1.txt" "$s/rebuilt-$1.txt"
    "$py" "$c/decimal_check.py" "$s/hist.txt" "$1" "$2"
done
