# Degree-2 GF(2) ANF symbolic RV32IMAC execution and read-only mapped runs

**Recognized programs.** `RV32SymEval.scanSym` symbolically executes bounded
RV32IMAC blocks over a validated `Layout` (`Layout.valid`) partitioning stack
word slots and arena byte slots into non-overlapping regions. Input arena bytes
and saved caller words are represented as constructive degree-2 GF(2) Algebraic
Normal Form bit polynomials (`RV32Anf.Anf`), grouped into 8-bit `SymByte` and
32-bit `SymWord` values stored in binary radix trees (`RV32SymTree.Tree`).
Bitwise `NOT` and `XOR`, shifts by concrete amounts, byte/word packing and
extraction, constant arithmetic, concrete control flow (including `.rodata`
jump-table loads via `compactAt`), stack word loads/stores, and arena byte/word
loads/stores are evaluated symbolically. Any `AND` or `OR` that would exceed
algebraic degree 2, any symbolic branch or jump target, any out-of-layout or
misaligned memory access, or any unsupported instruction fails closed (`none`).

**Mapped permissions.** `RV32Permissions.mappedStep` and `mappedRun`
(`RV32MappedPermissions.lean`) extend `RV32Permissions.step` and `run` with a
fallback to `RV32Memory.compactAt` (`c.lw`) reading aligned 32-bit words from a
separate read-only `rom` fetch image whose four bytes are non-writable
(`readOnlyWord rom writable`). `lift_mapped` embeds any ordinary
`RV32Permissions.run` into `mappedRun`; `mapped_append`, `mappedRun_frame`,
`mappedRun_widen`, `code_preserved_mapped`, `mappedStep_extends`,
`mappedRun_extends`, and `mappedRun_loaded` provide trace composition,
non-writable memory preservation, permission widening (requiring `moreWrite`
false on mapped `rom` bytes), and loaded-image transport.

**Theorems.** `Anf.eval_not`, `Anf.eval_xor`, `Anf.eval_and?`, `Anf.eval_or?`,
`SymByte.eval_*`, and `SymWord.eval_*` prove constructive bit-level soundness
without `Classical.choice` or canonical-order assumptions (`toggleNat` and
`togglePair` cancel equal terms modulo 2). `stepSym_sound`, `scanSym_sound`,
`loaded_scanSym`, and `loaded_ret_step` prove that a successful symbolic scan
plus loaded code and `.rodata` images imply exact concrete `mappedRun`
execution from any `SymState.Matches` initial machine state to a matching final
state, preserving all bytes where `layout.writable` is false.

**Controls and independent replay.** `LeanNative/Tests/RV32AnfTests.lean`
checks XOR/quadratic cancellation (`anf_xor_cancel`, `anf_quad_cancel`),
degree-2 Keccak `chi` (`anf_chi_degree2`, `symWord_chi_byte`, `chiProg_scan`),
and negative rejections for degree-3 products (`anf_degree3_rejected`),
overlapping layouts (`overlapLayout_rejected`), symbolic branches
(`symBranch_rejected`), out-of-bounds loads (`oobLoad_rejected`), misaligned
word accesses (`unalignedWord_rejected`), and mutated instructions
(`chiMutant_rejected`). All 45 theorems in `RV32MappedPermissions`,
`RV32Anf`..`RV32SymEval`, and `RV32AnfTests` are registered in
`LeanNative/Proofs/AxiomAudit.lean` (`{propext, Quot.sound}` only). In the
signer checkout, `python3 -B scripts/check_checked_permute.py` uses `scanSym`
and `loaded_scanSym` to verify all 24 rounds (`494,488` steps) of linked
`l_LeanKey_Fast_permute` (`0x1003a..0x10ec2` and `.rodata` `0x1a59c..0x1a650`)
against `LeanKey.Keccak.keccakF1600`, rejecting `.text` and `.rodata` mutants.

**Limits.** Guarantees are relative to the local RV32 decoder, `mappedRun`
memory model, and supplied `Loaded` code/`rom` hypotheses. Companion
[`RV32_SAIL_UNIFIED.md`](RV32_SAIL_UNIFIED.md) (`SignerMapped.refine_mappedStep`,
`refine_mappedRun`, and `scanPCsIn_covered`) lifts `mappedRun` and `.rodata`
`C.LW` word loads to generated C-enabled Sail RV32IMAC semantics under
`RomBacked`. ELF parsing, physical bus arbitration, traps, and general compiler
correctness remain outside this contract.
