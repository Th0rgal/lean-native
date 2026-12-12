#!/bin/bash
# compile-time A/A/B bench: old vs new lean-native build-exe (hybrid, thin LTO)
cd /workspace/lean-native
N=${N:-11}
OUT=/workspace/phase2/ct; mkdir -p $OUT
MODS="benchmarks/Wave3Dogfood/Xxh64Slice.lean benchmarks/Wave3Dogfood/JsonTape.lean benchmarks/Wave3Dogfood/SdfLayout.lean benchmarks/HotPolyBenchmark.lean /tmp/rows/R1.lean /tmp/rows/R2.lean /tmp/rows/R3.lean /tmp/rows/R4.lean"
run() { # bin mod tag
  local s=$(date +%s%N)
  /workspace/phase2/bins/lean-native.$1 build-exe $2 -o $OUT/$3.exe --backend=hybrid --lto=thin > $OUT/$3.log 2>&1
  local rc=$?
  local ms=$(( ($(date +%s%N)-s)/1000000 ))
  echo "$ms $rc $(sha256sum < $OUT/$3.exe | cut -c1-16)"
}
for m in $MODS; do
  b=$(basename $m .lean)
  run old $m w >/dev/null; run new $m w >/dev/null
  for i in $(seq 1 $N); do
    if (( i % 2 )); then a1=$(run old $m a1); bb=$(run new $m b); a2=$(run old $m a2)
    else bb=$(run new $m b); a1=$(run old $m a1); a2=$(run old $m a2); fi
    echo "$b $i A1 $a1 B $bb A2 $a2"
  done
done
