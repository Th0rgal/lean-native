#!/usr/bin/env bash
# Shared RV32 Sail model verification, scratch staging, and slice builders.

sail_init_toolchain() {
  export ELAN_TOOLCHAIN="$(<lean-toolchain)"
  [[ $(lean --version) == "Lean (version ${ELAN_TOOLCHAIN##*:v},"* ]] || { echo "Replay requires $ELAN_TOOLCHAIN in both checkouts" >&2; exit 1; }
  export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
}

sail_check_lean_files() {
  local f lines
  for f in "$@"; do
    lines=$(wc -l < "$f"); (( lines <= 350 )) || { echo "$f exceeds 350 LOC ($lines)" >&2; exit 1; }
    ! grep -Eq '\b(sorry|native_decide)\b' "$f" || { echo "Forbidden sorry/native_decide in $f" >&2; exit 1; }
  done
}

sail_stage_model() {
  local src=$1 extra_pins=$2 extra_targets=$3
  (
    cd "$src"
    test "$(git -C .lake/packages/Sail rev-parse HEAD)" = c816ea7ad03cce98d51acee252540fd4215fede8
    export LC_ALL=C
    local tree_hash
    tree_hash=$({
      find LeanRV32D .lake/packages/Sail/Sail -name '*.lean' -print0
      printf '%s\0' LeanRV32D.lean .lake/packages/Sail/Sail.lean {,.lake/packages/Sail/}{lakefile.toml,lake-manifest.json,lean-toolchain}
    } | sort -z | xargs -0 sha256sum | sha256sum)
    [[ ${tree_hash%% *} == a9c7a42d1bc3d131e4b2042a5493708f106a8ea1b82f683491f1396ff7e20599 ]] || { echo "Unexpected RV32D/Sail source or Lake input: $tree_hash" >&2; exit 1; }
    sha256sum -c <<'END'
bd4877931ee554d3e999b9311761df0a2e74f48612130b21b65f6e694cbffb79  .lake/packages/Sail/Sail/ArchSemSequential.lean
eb9ec1b112a99133f6f628a22c896a135a1e7738fa3eae6852f65bd7722f4fa3  LeanRV32D/Defs.lean
1cac9fd148fb69874573b044682517f1307774a46e17495ef2fa8ab23b5b32e6  LeanRV32D/Regs.lean
d3a0ab4036f549faf3784f8f322efb974709bb9ce53dd5bb3e250dc3de63517f  LeanRV32D/BaseInsts.lean
fe5e2ccf946adc68c540a8233bec92e789ed528ea3bac58c47524654d8446ab7  LeanRV32D/PlatformConfig.lean
bfe4b51e8f799bb03cdc4aa83af2f2b005c14cbfb801749d58d3b12c6572c68a  LeanRV32D/ZicbopInsts.lean
c3678e18ca3b7ed863109f73f4ac9d28bf4ca75d44214612562fe4caa1d54460  LeanRV32D/ZihintntlTypes.lean
e5bf1378558f223db0e1059d14c1f37d7cb96dab012e771bda33978117639a25  LeanRV32D/InstsEnd.lean
478045e21e3421c8d1f70bb732fd68fb230122d26b3a4f5797a8e312842f3fff  LeanRV32D/PcAccess.lean
95a22352e93f01cb8aeafd8ed25d6c1f881f47220f68a519fc1d8e671e26c12b  LeanRV32D/Step.lean
0d19af9bd1edd5f8b4165c8fe8dfa142759f76ff5c264994837f4cdb6d0311f4  LeanRV32D/ZicfilpRegs.lean
51f3cd7405ad1ee046dd1dd587f812039a952d2884ec4a8a6de383d2946cba55  LeanRV32D/AddrChecks.lean
END
    if [[ $extra_pins == 1 ]]; then
      sha256sum -c <<'END'
a53618a59a3bec4611aa19390359919ec9da0dead2aeac3473d13728f609e718  LeanRV32D/Mem.lean
f502f09d09c1c3b0e7bbb5acfc588a92a4a65deb6d2f555b3a083905eafbc025  LeanRV32D/Vmem.lean
581553a4a9fe4367d336b140dac61a435b11d9e64cf4972ec0c559921c7a66f0  LeanRV32D/VmemUtils.lean
21c7bd6497335416c815476edcfa3eee31818671ac9a2f3f77d63af69e95d542  LeanRV32D/SysControl.lean
38378a9f611c0702bf58cc0c54597a9a5eb8e74b9b5cbb0fae0f3bd8f8142f48  LeanRV32D/PmUtils.lean
3eb68da04ab77284dce42894857b4195fcb1481578a01b9a98ef633acc7afa92  LeanRV32D/SplitAccessUtils.lean
d95cf054d057e9dc6d02c6d0a1bea7b42a9c7b272fad9e6efc25691b72b96fa2  LeanRV32D/PmpControl.lean
a48267bf7e74b834396d330aa352d416bdb05e7579417ef725b89f64e566fabe  LeanRV32D/PmpRegs.lean
26ae82512c51f8cbe4e3e686b729a9f2ca6c4f9d8f336b5b74f4856203cffc61  LeanRV32D/Pma.lean
21631459881474673aead71c1933d945f4901e6e9490172125e4c2124f93c0ca  LeanRV32D/MemUtils.lean
END
    fi
  )
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  mkdir -p "$work/model/.lake/packages"
  local sail="$work/model/.lake/packages/Sail"
  git clone -q --no-hardlinks --no-checkout "$src/.lake/packages/Sail" "$sail"
  git -C "$sail" remote set-url origin https://github.com/rems-project/lean-sail
  git -C "$sail" checkout -q --detach c816ea7ad03cce98d51acee252540fd4215fede8
  cp "$src/.lake/packages/Sail/Sail/ArchSemSequential.lean" "$sail/Sail/"
  cp -R "$src"/{LeanRV32D,LeanRV32D.lean,lakefile.toml,lake-manifest.json,lean-toolchain} "$work/model/"
  model="$work/model"
  (
    cd "$model"
    sed -i 's/{ modes with vs :=/{ modes with\n    vs :=/' LeanRV32D/SdtrigConfig.lean
    sed -i 's/compare_value t.t_match t.size/compare_value (k_width := width.toNat) t.t_match t.size/g' LeanRV32D/SdtrigControl.lean
    sha256sum -c <<'END'
cb0e7b37817b2f702a779ad5f7bee91cbfe7ff1ecc88e547380714c0b391a8dd  LeanRV32D/SdtrigConfig.lean
b16655afea56e9c1ffb010a513f089d77bc1e8324e7c49d3d1318a9512e23dd2  LeanRV32D/SdtrigControl.lean
END
    # shellcheck disable=SC2086
    lake build LeanRV32D.BaseInsts LeanRV32D.ZicfilpRegs LeanRV32D.ZicbopInsts LeanRV32D.ZihintntlTypes LeanRV32D.ZaamoInsts LeanRV32D.MextInsts LeanRV32D.Mem LeanRV32D.Vmem $extra_targets
  )
  lake build LeanNative.Proofs.RV32Words LeanNative.Proofs.AxiomCone LeanNative.Semantics.RV32MemoryLocality LeanNative.Semantics.RV32ScalarLoaded LeanNative.Semantics.RV32Permissions LeanNative.Semantics.RV32MappedPermissions LeanNative.Semantics.RV32SymEval
  export LEAN_PATH="$work:$model/.lake/build/lib/lean:$model/.lake/packages/Sail/.lake/build/lib/lean:$PWD/.lake/build/lib/lean"
}

sail_build_base_slices() {
  python3 - "$model/LeanRV32D/InstsEnd.lean" > "$work/SailWordOps.lean" <<'PY'
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text()
print("import LeanRV32D.BaseInsts\nimport LeanRV32D.ZicfilpRegs\nimport Lean\nopen Sail Sail.ArchSem\nnoncomputable section\nnamespace LeanRV32D.Functions\nopen ExecutionResult instruction rop iop sop regidx Register")
for name in ['RTYPE', 'ITYPE', 'SHIFTIOP']:
    m = f'\ndef execute_{name} '
    assert source.count(m) == 1, f'expected unique {name} clause'
    s = source.index(m); print(source[s:source.index('\n\n', s)])
prepare, = [l.strip() for l in Path(sys.argv[1]).with_name('Step.lean').read_text().splitlines() if l.strip() == 'writeReg nextPC (BitVec.addInt (← readReg PC) 4)']
print(f'def prepareWord : SailM Unit := do\n  {prepare}\n  pure ()\nopen extension ExceptionType')
clauses = []
for fn, name, repl in [('Fetch','isRVC','rvcProfile (currentlyEnabled : extension → SailM Bool)'),('BaseInsts','jump_to','jumpProfile (currentlyEnabled : extension → SailM Bool)'),('ZicfilpRegs','update_elp_state','updateProfile (currentlyEnabled : extension → SailM Bool)'),('InstsEnd','execute_JALR','jalrProfile (jump_to : BitVec 32 → SailM ExecutionResult) (update_elp_state : regidx → SailM Unit)')]:
    text = source if fn == 'InstsEnd' else Path(sys.argv[1]).with_name(fn + '.lean').read_text()
    m = f'\ndef {name} '; assert text.count(m) == 1
    s = text.index(m) + len(m); clauses.append(f'def {repl} ' + text[s:text.index('\n\n', s)])
    if name in ('execute_JALR', 'isRVC'):
        print(text[s-len(m):text.index('\n\n', s)].replace('def isRVC ', 'def wordIsRVC '))
print("local instance {width : Nat} : BEq (BitVec width) := ⟨fun left right => left.toNat == right.toNat⟩\nlocal instance : BEq regidx := ⟨fun left right => match left, right with\n  | .Regidx lhs, .Regidx rhs => lhs.toNat == rhs.toNat⟩\n" + '\n'.join(clauses))
print('open Lean Elab Command in\nrun_cmd do\n  let j := mkApp (mkConst ``jumpProfile) (mkConst ``currentlyEnabled)\n  let u := mkApp (mkConst ``updateProfile) (mkConst ``currentlyEnabled)\n  for (o, s) in [(``wordIsRVC, mkApp (mkConst ``rvcProfile) (mkConst ``currentlyEnabled)), (``jump_to, j), (``update_elp_state, u), (``execute_JALR, mkApp2 (mkConst ``jalrProfile) j u)] do\n    let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst o) s | throwError "kernel equality failed for {o}"\n    logInfo m!"kernel equality with generated lookup: {o}"\nend LeanRV32D.Functions')
PY
  (cd "$work" && lean -DwarningAsError=true -o SailWordOps.olean SailWordOps.lean)
  python3 -B scripts/extract_rv32_sail_decoder.py "$model/LeanRV32D" > "$work/SailDecode.lean"
  (cd "$work" && lean -DwarningAsError=true -o SailDecode.olean SailDecode.lean)
  python3 -B scripts/extract_rv32_sail_rvc.py "$model/LeanRV32D" > "$work/SailRvc.lean"
  (cd "$work" && lean -DwarningAsError=true -o SailRvc.olean SailRvc.lean)
}

sail_build_ctrl_mem_slices() {
  python3 -B scripts/extract_rv32_sail_ctrl.py "$model/LeanRV32D" > "$work/SailCtrl.lean"
  (cd "$work" && lean -DwarningAsError=true -o SailCtrl.olean SailCtrl.lean)
  python3 -B scripts/extract_rv32_sail_vmem.py "$model/LeanRV32D" > "$work/SailCtrlMem.lean"
  (cd "$work" && lean -DwarningAsError=true -o SailCtrlMem.olean SailCtrlMem.lean)
}

sail_run_downstream() {
  if (( $# )); then
    cd "$caller"
    export RV32_SAIL_PATH="$LEAN_PATH"
    unset LEAN_PATH
    "$@"
  fi
}
