set -eu
bin="${TMPDIR:-/tmp}/erdos-moving-$$"
trap 'rm -f "$bin"' EXIT
for dir in . convex; do
  c++ -std=c++17 -O3 "$dir/check.cpp" -o "$bin"
  "$bin"
done
"${PYTHON:-python3}" verify.py
"${PYTHON:-python3}" convex/certificate.py
"${PYTHON:-python3}" grid.py
