# In-place byte-array XOR on RV32IM

- repo: `Th0rgal/lean-native`
- sync_commit (compiler and machine baseline): `726ee3dfcada6ee987e726cb37d4e32093a39319`
- covered_files: `LeanNative/Semantics/RV32{CopyRange,ChecksumOffsets,WriteLoaded,Transform,Xor,XorDenied}.lean`,
  `LeanNative/Proofs/RV32Xor{,Images,Mutants}.lean`, `LeanNative/Tests/RV32Xor.lean`,
  `scripts/check_rv32_buffers.py`, `scripts/rv32_flat_buffers.ll`

**Replay.** With the pinned Lean and LLVM/Clang/LLD 18, run
`python3 -B scripts/check_rv32_buffers.py --xor --mutations`, then
`lake build LeanNative.Proofs.AxiomAudit`. The driver compiles the source via
`lean-native emit-llvm --arch riscv64`, retargets with RV32IM ILP32 LTO and
checks the selected symbol addresses and bytes against the committed fixture.
Initial ELF SHA-256: `4e55ae00a4fef0392e17c24ee81e195fd0bc6f318861ee155e974461566ffc27`.
With LTO `-mattr=+m`: `b7f71fc83326a3fa82776746cfd044186faa9a7c93a491575fc9c3049d1abf6c`.
The hash is a receipt, not a proof of ELF loading.

**Claim.** `RV32Xor.source_correct` combines a pure `Xors` equation and a
successful `checkImage` into `Placed`. The same tactic proves both premises for
1, 2, 4 and 8 bytes at original and reduced-argument entries. For every loaded
mapping, word-aligned link, represented disjoint nonwrapping flat arrays at
a0 and a1, and readable prefixes with writable destination prefix, execution
returns to the link after `4*n+1` steps with a0 unchanged. The destination
represents the Lean result. The source, bytes outside the destination prefix,
non-temporary registers and any initially protected code are preserved.

**Why it works.** `RV32Transform.scan_correct` checks an arbitrary plan of
sorted XOR operand lists over two input prefixes. It tracks actual register
writes and checks both halves of each store instruction under the loaded map.
Destination reads must not revisit stored bytes. Each store must use the next
destination offset and the correct operand multiset; a clobbered pointer cannot
be used again. The copy and transform proofs share `MappedPrefix.extend`.
`or_not_xor` refutes the OR mutant on concrete inputs 3 and 5; `wrong_source`
refutes the identity function. CI also checks 56 linked instruction mutations,
locating XOR and store opcodes before changing their operands. `swapped_spec`
exercises reversed source operands. `protected_two` instantiates code backing
at entry and exit, tight permissions, a mapped continuation and inaccessible
suffixes. `stale_a1` and `post_store_read` distinguish pointer clobber and
reading an already overwritten byte from their valid controls.

**Return boundary.** `Placed.firstExit` additionally requires an external link.
`RV32Permissions.run_loaded` transports every isolated step to the larger map,
including memory effects. `FirstExit.earliest` and `FirstExit.unique` establish
minimality and uniqueness of the exit and its machine state.

**Failure.** `xor_failure` proves that a checked image loaded at the entry
fails at its full execution budget iff any required source read, destination
read or destination write is denied. This permission equivalence does not need
separation or a byte-array representation. It is not a rollback guarantee:
`partial_write_before_denial` observes the first changed byte before a denied
second store. The model returns `none`, not an architectural trap record.

**Limits.** Functional correctness does not cover overlapping arrays, managed Lean
objects, reference counting, boxed entry points, loops, compressed instructions,
or calls. The flat adapter is test-only. Trust remains in source interpretation,
the kernel, symbol extraction and loading, permission enforcement and fidelity
of the RV32 model to the target. No SCE or physical signer claim follows.
