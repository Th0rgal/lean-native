#!/bin/bash
cd /workspace/lean-native; D=/workspace/phase2/ctd; mkdir -p $D
for m in benchmarks/Wave3Dogfood/Xxh64Slice.lean benchmarks/Wave3Dogfood/JsonTape.lean benchmarks/Wave3Dogfood/SdfLayout.lean benchmarks/HotPolyBenchmark.lean /tmp/rows/R1.lean /tmp/rows/R2.lean /tmp/rows/R3.lean /tmp/rows/R4.lean; do
  for v in old new; do
    /workspace/phase2/bins/lean-native.$v build-exe $m -o $D/d.exe --backend=hybrid --lto=thin > $D/$v.log 2>&1; rc=$?
    e=$(sha256sum < $D/d.exe | cut -c1-16); l=$(sha256sum < $D/d.exe.lnir.ll | cut -c1-16)
    eval "${v}_d=\"$rc $e $l\""
  done
  echo "$(basename $m .lean) old[$old_d] new[$new_d] match=$([ "$old_d" == "$new_d" ] && echo yes || echo NO)"
done
