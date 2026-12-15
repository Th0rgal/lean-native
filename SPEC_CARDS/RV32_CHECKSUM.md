# Fixed-prefix byte XOR to RV32IM

- repo: `Th0rgal/lean-native`
- sync_commit (compiler and machine baseline): `43b1cf9da3500d627d62680eb302293c0679967b`
- covered_files: `LeanNative/Semantics/RV32{Checksum,ChecksumDenied,ChecksumOffsets,ReadLoaded}.lean`,
  `LeanNative/Proofs/RV32Checksum{,Images,Mutants}.lean`, `LeanNative/Tests/RV32Checksum.lean`,
  `scripts/check_rv32_buffers.py`, `scripts/rv32_flat_buffers.ll`

**Replay.** Run `python3 -B scripts/check_rv32_buffers.py --checksum --mutations`
and `lake build LeanNative.Proofs.AxiomAudit`. The former runs Lake to resolve dependencies and link the driver, the
production `emit-llvm --arch riscv64` path, Clang/LLD 18 RV32IM LTO with the
test adapter, extraction and fresh source elaboration. The latter replays the
committed literal images without LLVM. `--write` refreshes the images after
proof success. The initial eight-entry ELF SHA-256 was
`b8c4d6844308c804e3ce225481290e95f0f95f04035ed641941f3cea668b02b8`.
With balanced, reversed and shuffled definitions the fourteen-entry ELF was
`84535491a7dfdcfe3d46d170559041be28a5ba892d80eb1fd2a568cec8569347`.
With LTO `-mattr=+m` it is `4574ed3f0e2f0318832caa54fd5ae24621e8ff9efe70847e8396e58b9e82c35e`.
The comparison binds selected symbol addresses and bytes, not the entire ELF.

**Guarantee.** `RV32Checksum.source_correct` takes any `Kernel last` satisfying
the purely mathematical `Sums` and a successful `checkImage`. `rv32_checksum`
discharges both for the 1-, 2-, 4- and 8-byte definitions, each at its original
and reduced-argument entry. The result is `Placed`: a nonwrapping, word-aligned
image, a loading witness, the source equation and execution under every mapping
containing the bytes. For a represented flat array at a0 with the prefix readable
and an aligned link, execution takes exactly twice the prefix length in modeled
instructions. It returns the named Lean result in a0, preserves non-temporary
registers and leaves the entire data map unchanged. No write permission is needed.
`Placed.prefixExecution` requires representation only through the last input
byte; `different_suffix` exercises a mismatched suffix. `Placed.execution`
retains the full-array interface as a corollary.

**Failure.** `checksum_failure` proves that a checked image under any loaded
mapping returns `none` exactly when at least one requested byte is unreadable.
It uses an indicator for each denied offset: successful reads cannot introduce
that indicator, but the complete XOR plan includes it exactly once. This claim
about the permission model needs no assumption about actual buffer contents.

**Mechanism.** Each tracked register denotes an XOR of source offsets. A load
requires the original base still in a0, a valid in-prefix displacement and all
decoder-priority checks. The final load can overwrite a0. XOR concatenates
offsets; the result must be a permutation of the exact prefix. Source-side
associative/commutative normalization also retains multiplicity. This permits
interleaved loads and arithmetic and reassociation, not just a particular
instruction ordering. The scanner accepts only full-width LBU, XOR and the
terminal `jalr x0, ra, 0`. Its exact length rule intentionally rejects padding.

**Counterexamples.** `two_runs` uses a three-byte array with an unreadable
suffix. `duplicate_read` refutes the execution postcondition for a changed
second offset: the program returns zero rather than six. `rejected` checks
operand, operator, repeated offset and pointer clobber. The script requires
kernel proofs of rejection for three mutations per linked entry, plus an
interior XOR-to-OR and operand change for every multi-byte entry.

**Return boundary.** With the additional requirement that the link lies
outside the symbol, `Placed.firstExit` proves the first external PC is the
link. Every prior step agrees with the isolated image. `internal_link` rules
out this stronger claim when the link is the second instruction. The weaker
fixed-step `Placed.execution` does not require an external link.

**Boundary.** The [flat-buffer ABI](RV32_BYTE_COPY.md) applies, with an added
zero-extension shim. This is not a proof of managed arrays, heap layout,
reference counting, the compiler passes, the loader, or Sail correspondence.
The Lean kernel, source interpretation, host ELF extraction, loaded mapping,
and platform fidelity remain explicit boundaries. Instruction count is not a
timing or side-channel guarantee.
