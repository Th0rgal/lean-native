# Dynamic byte copy and XOR

**Claim.** `LeanNative.RV32WriteLoop.source_correct` quantifies over a Lean
`Kernel`, a PC and linked symbol bytes. `checkImage` selects one of two
descending schedules by extent, checks instruction widths, alignment, address
range and every decoded operation, including the guard, back edge and return.
`rv32_write_loop` checks this Boolean in the kernel and unfolds the source to
prove the base and recursive equations. No per-function execution proof or
assumed iteration theorem enters `source_correct`. `Executes` takes the
operation and instruction budget independently of the decoder. `Placed`
also requires the claimed byte extent. Each fixture supplies all three
explicitly rather than deriving the expected operation from its own bytes.

**Inputs.** a0 points at the destination, a1 is the UInt32 count and a2 points
at the borrowed source. The count fits both arrays. Full buffers are represented,
nonwrapping and disjoint. Only the prefix needs permissions: source read,
destination write and, for XOR, destination read. The return link is word aligned.

**Outputs.** `Placed.execution` on any loaded mapping returns the destination
pointer, preserves non-temporary registers and represents the Lean result.
`Placed.source.result` characterizes each output byte and size. Source and
memory outside the destination prefix are unchanged. Initially code-backed,
nonwritable executable memory remains backed. An external link gives first exit.
Zero executes two instructions with no data access. Nonzero copy takes `7n + 4`
instructions and XOR `9n + 4`; neither is a cycle or constant-time claim.

**Partial mappings.** `Placed.prefix_execution` needs representation and
separation only for the two count-byte prefixes, not the unused tails. It
relates the output prefix to the original unsliced Lean call and retains the
memory frame, register, code and first-exit guarantees. At zero count no
data bytes are required. `boundary_prefix` instantiates the linked XOR at
destination `0xffffffff` with two-byte Lean arrays and one writable byte.

**One backing allocation.** `Placed.arena_execution` starts from one
nonwrapping represented array and two disjoint, bounded offset ranges.
It returns a representation of the entire array after splicing in the Lean
result. `Recurrence.arena_result` specifies size and each byte directly from
the original array. `arena_xor` uses the linked XOR on six bytes ending at
`0xffffffff`, with only two writable bytes. `empty_end_view` covers the
zero-length one-past-end pointer wrapping to zero. The machine still takes
two interior pointers in a0 and a2, not a checked arena base plus offsets.
These proofs do not cover a runtime pointer check, index conversion or trap.

**Reproduce.** Lean 4.36 and LLVM 18, from the repository root:

```sh
lake build LeanNative.Proofs.AxiomAudit lean-native
python3 -B scripts/check_rv32_buffers.py --no-build --write-loop --mutations
```

`emit-llvm` plus the test flat-buffer and index adapters, RV32IM LTO and LLD
produced the four-entry ELF `d84032e91bc7acd9cc57f22cee10eac8c61c1c921986b5275329b8bd6e252adf`.
Adding `xorBytesComm` relocates both copy entries. The six-entry SHA-256 is
`a7d68f30975e962fb3c2dfc3473a644056e5a80d701f1705a6c546647b2c4521`.
The replay pins that digest and checks both ordinary and reduced entries.
It targets every instruction in each symbol and rejects 104 instruction
mutations and incompatible RV32E metadata. `xor_not_copy` refutes a false copy
claim by executing the XOR image with one byte at each address-space extreme.
`or_not_xor` refutes the execution claim for an OR substitution. With two
consistent views of the same memory, `overlap_excluded` shows descending
copy returning a first byte of 2 where the source semantics requires 1.
Both XOR sources bind the source byte first and emit the same XOR operand
order. `reversed_xor` checks the other register order on a modified image,
not an additional compiler output. Duplicate operands fail validation.
The source recurrence tactic can also accept an unhoisted commuted XOR.
That does not certify its different load order: the linked checker rejects
the unsupported schedule. The replay now flips an XOR register operand in
all four ordinary and reduced XOR entries in addition to the OR substitution.

**Failure.** `Placed.failure` characterizes failure at the full instruction
budget on any loaded mapping, even without array representations. Failure
occurs iff a required permission is absent at a modular prefix address.
`RV32Permissions.run_agrees` transfers both success and failure under arbitrary
permissions when the isolated run succeeds with unrestricted permissions.
`partial_run` gives the exact intermediate data and remaining count after
any number of permitted iterations, requiring no permissions for later ones.
`partial_xor` exhibits the second byte already modified after 12 instructions
even though the first byte is not writable and the full run fails. `none` is
not a rollback guarantee. `RV32WriteDenied` checks the first and second
stores of both linked loops, including the denied address, the effect of
granting permission at that step and failure for all larger budgets.

**Limits.** This does not verify general Lean heap management, overlapping
buffer semantics, trap handlers or rollback. The extracted symbol bytes
are checked, not the extractor, ELF loader, ISA implementation or device.
The frontend must identify the intended source definitions. Compiler and linker
correctness are not premises for accepted symbol executions.
