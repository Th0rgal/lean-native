#!/usr/bin/env bash
set -euo pipefail
model=$(realpath "${1:?pass the generated Lean_RV32D directory}")
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
(
  cd "$model"
  test "$(git -C .lake/packages/Sail rev-parse HEAD)" = c816ea7ad03cce98d51acee252540fd4215fede8
  sha256sum -c <<'END'
eb9ec1b112a99133f6f628a22c896a135a1e7738fa3eae6852f65bd7722f4fa3  LeanRV32D/Defs.lean
1cac9fd148fb69874573b044682517f1307774a46e17495ef2fa8ab23b5b32e6  LeanRV32D/Regs.lean
d3a0ab4036f549faf3784f8f322efb974709bb9ce53dd5bb3e250dc3de63517f  LeanRV32D/BaseInsts.lean
e5bf1378558f223db0e1059d14c1f37d7cb96dab012e771bda33978117639a25  LeanRV32D/InstsEnd.lean
END
  lake build LeanRV32D.BaseInsts
)
lake build LeanNative.Semantics.RV32Leaf LeanNative.Proofs.AxiomCone
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$model/.lake/build/lib/lean:$model/.lake/packages/Sail/.lake/build/lib/lean:$PWD/.lake/build/lib/lean"
python3 - "$model/LeanRV32D/InstsEnd.lean" > "$work/SailWordOps.lean" <<'PY'
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
print('''import LeanRV32D.BaseInsts
open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D.Functions
open ExecutionResult instruction rop iop sop regidx Register''')
for name in ['RTYPE', 'ITYPE', 'SHIFTIOP']:
    marker = f'\ndef execute_{name} '
    if source.count(marker) != 1:
        raise ValueError(f'expected unique {name} clause')
    start = source.index(marker)
    print(source[start:source.index('\n\n', start)])
print('end LeanRV32D.Functions')
PY
(cd "$work" && lean -DwarningAsError=true -o SailWordOps.olean SailWordOps.lean)
cd verification/rv32-sail
lean -DwarningAsError=true -o "$work/Registers.olean" Registers.lean
lean -DwarningAsError=true -o "$work/Words.olean" Words.lean
lean -DwarningAsError=true --stdin <<'END'
import Words
import LeanNative.Proofs.AxiomCone
open Lean Elab Command LeanNative.RV32Sail in
run_cmd do
  let roots := [``ports, ``distinct, ``Runs.bind, ``Runs.deterministic, ``LeanNative.RV32Sail.read,
    ``LeanNative.RV32Sail.write, ``binary, ``alu_registers, ``immediate, ``complement,
    ``shifts, ``xor_chain, ``or_not_xor]
  for root in roots do
    let deps ← liftCoreM <| Lean.collectAxioms root
    for dep in deps do
      unless [``propext, ``Quot.sound].contains dep do
        throwError "unexpected axiom {dep} in {root}"
    logInfo m!"{root}: {deps}"
  let violations := LeanNative.Proofs.auditExecutableCone (← getEnv) roots
  unless violations.isEmpty do
    throwError "unexpected dependencies: {LeanNative.Proofs.renderConeViolations violations}"
END
