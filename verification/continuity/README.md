# Proof continuity: Linux x86-64 hybrid vertical slice (`continuity.v3`)

## Commands

Offline inventory + `AxiomAudit` check (Python 3 + Git only; no compiler or network):

```sh
python3 -B verification/continuity/report.py --require-l3
python3 -B verification/continuity/test_report.py
python3 -B verification/continuity/slice.py > /tmp/SipMain.lean
```

Live mechanical ELF cross-boundary validation + authenticated `L4` report (requires built
`.lake/build/bin/lean-native` on Linux x86-64):

```sh
python3 -B verification/continuity/validate_artifact.py --self-test
python3 -B verification/continuity/validate_artifact.py --require-l4 --out /tmp/sip_l4_receipt.json
python3 -B verification/continuity/report.py --artifact-receipt /tmp/sip_l4_receipt.json --require-certified
```

## Certified frontier (`continuity.v3`)

`report.py` pins the reviewed Git tree across `INPUTS` (`TREE`) and verifies that every
theorem cited in `CONTRACTS` or `SLICE_INSTANCES` exists at a unique source location and is
registered in `LeanNative/Proofs/AxiomAudit.lean`'s `pureKernelTheorems`
(`only [propext, Classical.choice, Quot.sound]`, `0 sorryAx`, `0 native_decide`,
`0 trustCompiler`, `0` `bv_decide` SAT axioms).

Maturity levels are strictly separated:

- **L0** — Unverified boundary (explicit TCB).
- **L1** — Syntactic per-run translation validation or differential evidence (`ingest`:
  `IngestCert.validateDecl = true` across all 8 `SipRound.lean` and `SipMain.lean`
  declarations in `LeanNative/Tests/ContinuitySliceTests.lean`).
- **L2** — Independently verified transformation/model under explicit interface assumptions
  (`heap`: `sipRoundV1Boxed_omni_distinct` and `sipRoundV1Boxed_aliased_rc1_rejected` on
  `l_sipRoundV1___boxed` in `OmniEval`).
- **L3** — Compositionally verified production path with discharged preconditions in the
  pure Lean 4 kernel (`lnir0_to_emitted_llvm_ir`: `opt` → `cone` → `lower` → `attrs` →
  `print`, connecting universal 64-bit `SipRound` source specifications and `LNIR0`
  `OmniEval` through `optimizeModuleCore`, `BuildExe.closeNativeCone` (`selected`),
  DAG `.jp`/`.jmp` + default-`cases` SSA lowering, `ExtAttrs.emitModuleLLVMExtAttr?`, and
  `LLVMAst.parseModule` to `LLVMAst.execFn` for all `2^128` 64-bit input pairs).
- **L4** — Validated final executable artifact bound to exact SHA-256 digests and an
  explicitly bounded TCB (`lnir0_to_validated_x86_64_elf`, awarded **only** when
  `validate_artifact.py` produces a `continuity.artifact.v1` receipt).

`BackendReceipt.proved_decls` from `lean-native build-exe` remains an AST round-trip
eligibility flag, never a semantic proof; `report.py --require-certified` fails closed
without an authenticated `continuity.artifact.v1` receipt and rejects raw `BackendReceipt`
inputs.

## What `validate_artifact.py` checks on the live hybrid ELF

Running `lean-native build-exe --backend=hybrid --lto=off` once with
`LEAN_NATIVE_KEEP_WORK_DIR` preserves `stock.c`, `lean_native_rt.bc`, `stock.o`, `lnir.o`,
`sip_main.lnir.ll`, and `sip_main` before temporary cleanup and checks:

1. **C / LLVM IR ABI alignment:** `stock.c` strips all 13 native definitions down to
   `extern` prototypes (`uint64_t l_sipRoundV1(uint64_t, uint64_t)`), `.lnir.ll` defines
   `define ccc i64 @l_sipRoundV1(i64, i64)`, and every non-intrinsic `call` satisfies
   `callSiteExtAttrSafe` (no unannotated narrow `i1`/`i8`/`i16` call arguments/returns).
2. **Symbol partition & relocations:** `stock.o` and `lnir.o` have zero overlapping strong
   global definitions, `<_lean_main>` in `stock.o` has a direct `R_X86_64_PLT32` relocation
   to `l_sipRoundV1`, `<_lean_main>` in the final ELF resolves `callq` directly to
   `<l_sipRoundV1>`'s VMA, and `<l_sipRoundV1>` (29 bytes) and `<l_rotl64Sip>` (17 bytes)
   contain **0** internal relocations.
3. **Pure-kernel x86-64 `.text` equivalence:** `<l_sipRoundV1>` and `<l_rotl64Sip>` `.text`
   bytes in `lnir.o` and the final ELF match byte-for-byte against `x86SipRoundV1Bytes` and
   `x86Rotl64SipBytes`, whose decoded register-machine semantics are proved equal to
   `sipRoundV1Spec` and `rotl64SipSpec` for all `2^128` 64-bit input pairs in
   `LeanNative/Proofs/Continuity/SipRoundSlice.lean`.
4. **Live vectors & 3 falsification controls:** verifies `(1, 2) -> 15032795139`,
   `(18446744073709551615, 1) -> 1073750016`, SipHash-2-4 IV/boundary/32 PRNG pairs, and
   `2^64` rejection; rejects swapped `stock.o`/`lnir.o` providers and unstripped `stock.c`;
   and patches byte 24 (`0x11 -> 0x12`, rotation `17 -> 18`) inside `<l_sipRoundV1>` in the
   final ELF, confirming live stdout changes from `15032795139` to `8590737411` (proving CPU
   execution dispatches to `lnir.o`'s `<l_sipRoundV1>`) and that both the `.text` byte gate
   and vector gate reject the mutated binary.

## Remaining discontinuities (`proof_gap_ledger`)

`front` and `lcnf` remain `L0` (Lean 4.36 elaborator and `.impure` LCNF lack a formal
operational semantics in Lean; `ingest` is `L1` syntactic uniqueness only). Boxed-wrapper
`ByteMem` lowering across internal scalar helper calls (`heap`, `L2`), general Clang `-O3`
x86-64 translation validation beyond the kernel-decoded slice functions, narrow-integer
call-site `PP`/`Parse` extension attributes, and stock `EmitC` `_lean_main` stdin/stdout
marshaling are tracked with explicit closure criteria in `proof_gap_ledger`.
