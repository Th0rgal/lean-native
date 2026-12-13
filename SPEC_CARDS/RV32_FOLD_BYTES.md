# Variable-length byte folds on RV32IM

- repo: `Th0rgal/lean-native`
- sync_commit (compiler and machine baseline): `249c5452acaa9349b7099cc43fdb61834f1b3110`
- covered_files: `LeanNative/Semantics/RV32FoldBytes.lean`,
  `LeanNative/Proofs/RV32FoldBytes{,Images,Mutants}.lean`,
  `LeanNative/Tests/RV32FoldBytes.lean`, `scripts/check_rv32_buffers.py`,
  `scripts/rv32_flat_buffers.ll`, `scripts/rv32_flat_indices.ll`

**Replay.** Run `python3 -B scripts/check_rv32_buffers.py --fold --mutations`
and `lake build LeanNative.Proofs.AxiomAudit`. The driver uses `lean-native
emit-llvm --arch riscv64` followed by Clang/LLD 18 RV32IM ILP32 LTO. The
original and reduced entries for `sumBytes`, `xorBytes`, `mulBytes` and
`commutedSum` are compared with committed address and byte fixtures. Pass
`-mattr=+m` to LLD's LTO backend as well as `-march=rv32im` to Clang. Without
this the IR-only link targeted RV32I and required `__mulsi3` for multiplication.
The eight-entry ELF has SHA-256
`052550dbc241144d3f0b3b5402f15dbbda1fcc8af733a5c8b8f2060d106bbc62`.
The initial four-entry ELF had SHA-256
`cdeedf8f40a841dbfcde7933046f4e4fd2d0b67a89141f34a2b5c1f92fcc4d00`.

**Claim.** `RV32FoldBytes.source_correct` derives `Placed` from decoded bytes,
instruction widths and two source equations (`Recurrence`). `rv32_fold_bytes`
infers the ALU operation and checks all three premises, including the operation
itself. The tactic also tries commutativity of UInt32 addition and multiplication
when LLVM reverses the source operands. There is no proof input per iteration.
For every loaded mapping, aligned
return link, accumulator a0 and count a1, the count must fit the source array.
Only the count-sized prefix at a2 must be represented, nonwrapping and readable.
Zero requires no mapped data. The highest address read may be `0xffffffff`.
The machine returns the Lean result in a0, preserves all data and non-temporary
registers and takes two steps for zero, otherwise `6 * count + 3`. For a link
outside the image this is the first exit. These are instructions, not cycles.

**Coverage.** A zero guard skips the bias and loop. Otherwise a2 is biased by
minus one modulo 2³²; the effective load address is the original base plus
the decremented index. Induction on the count justifies descending reads and
the back edge. Only the checked nine-instruction schedule is supported.
`Placed.unique` constructs just that prefix, without bounding the unused tail. Hence
`xor_not_sum` refutes a valid XOR substitution on input `(1, 1, #[1])`, even
though both operations are supported. `zero_no_read` and `denied_second_read`
exercise empty and partially readable prefixes. CI also checks 80 structural
mutations and rejects RV32E metadata.

**Failure.** `fold_failure`, exposed by `Placed.failure`, proves that at the exact step budget a loaded,
checked image fails iff some address in the count-sized prefix is unreadable.
This holds for arbitrary register contents, memory and write permissions,
even without source equations or a represented array. Addresses in this
machine-only statement use modular arithmetic; it does not license wrapping
arrays in the source theorem.

**Boundary.** The fixture adapters represent indices as untagged offsets and
make decrementing their reference counts a no-op. They are test-only, not a
managed Lean runtime or a proof of object lifetime. The theorem checks the
resulting bytes directly, not the adapters or compiler passes. ELF extraction,
source selection, actual loading, machine-model fidelity and hardware remain
separate obligations. This is not a timing or side-channel guarantee.
