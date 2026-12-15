# RV32 byte transfer

- repo: `Th0rgal/lean-native`
- sync_commit (reviewed baseline): `726ee3dfcada6ee987e726cb37d4e32093a39319`
- covered_files: `LeanNative/Semantics/RV32{ByteCopy,Permissions,PermissionsLocality,CopyRange,CopyLoaded,CopyDenied,Buffers}.lean`,
  `LeanNative/Proofs/RV32{ByteCopy,Buffers,BufferImages,BufferMutants}.lean`,
  `LeanNative/Tests/RV32Buffers.lean`, `scripts/check_rv32_{scalar,buffers}.py`, `scripts/rv32_flat_buffers.ll`

**Input.** `RV32ByteCopy.inferPair` takes an instruction fetch map and PC.
It recognizes an adjacent LBU and SB, checks decoder precedence, and requires
the load destination to be nonzero and the store source to match it. Neither
the addresses nor the register numbers are fixed.

**Guarantee.** `infer_correct` characterizes two `RV32Memory.run` steps for
every accepted pair and initial machine. With both accesses permitted the PC
advances by eight, the temporary holds the zero-extended byte and exactly the
destination is updated. `frame` and `reg_frame` describe the untouched state.
Otherwise the run yields `none`; this is not physical fault atomicity.
`destination_eq` evaluates the store base **after** the load. The source and
destination may coincide. A caller requiring a fixed pre-load pointer must
exclude the temporary as store base or establish the effective address.

**Fixed ranges.** `RV32CopyRange.run_prefix` checks consecutive LBU/SB pairs
at increasing immediate offsets. It infers each scratch register, permits
reuse of the source pointer only on the last load and preserves the destination
pointer. `copy_correct` adds the return, with a0 destination, a1 source and
caller temporaries only. For nonwrapping disjoint buffers and permitted bytes,
`2 * length + 1` steps return to the masked link. Each destination byte equals
the corresponding initial source byte; every other byte and all saved register
reads are unchanged. The exclusive end may be 2^32. No claim is made for
overlap, denial of a later access, or code after the return.

**Permissions.** `RV32Permissions.copy_exact` and `copy_failure` distinguish
source readability from destination writability. `copy_separate` lifts this
to the entire checked range. `run_same` recovers the original `RV32Memory.run`
when both predicates coincide, for any fuel. `asymmetric_access` checks a
read-only source, a write-only destination and both denial cases. A denied
store still leaves a successful one-step prefix with an updated register.
`CodeBacked` requires fetched bytes to match data and be nonwritable.
`code_preserved` proves this still holds after a checked copy under that
precondition; it does not establish physical memory protection.

**Boundary.** The model uses immutable instruction fetch, modular addresses
and ordinary byte memory. The independent permission rule extends `step`,
not the separate legacy `mappedStep` ROM model. It does not add C.LW or
establish C.LW/LW equivalence. No MMIO, interrupt, MPU or trap semantics
are established. This is not yet a compiler theorem for a Lean array primitive
or a memory loop. The return is a model PC, not an instruction fetch there.

**Reproduce.** `lake build LeanNative.Proofs.AxiomAudit` checks the general
theorems, a concrete LBU/SB pair and a store-base alias for every memory and
permission map. Mutants cover a mismatched source, x0 temporary, truncation
and odd instruction PC. The positive fixture corresponds to `lbu a2,0(a1)`
followed by `sb a2,0(a0)`; no assembler correctness premise is used.
`lake env python3 -B scripts/check_rv32_copy.py` compiles independent C fixtures
of length 1, 2, 4 and 8 with Clang/LLD 18, extracts linked RV32IM symbols and
checks the exact isolated bytes against the memory contract in Lean. The C
input only generates fixtures. Neither C semantics nor Lean source lowering
is assumed or proved. ELF extraction and actual loading remain trusted.
`copy_mutants` checks wrong offsets, premature pointer reuse, wrong return
and truncation; `range_edges` covers overlap and address-space boundaries.

## Lean ByteArray to linked bytes

Run `python3 -B scripts/check_rv32_buffers.py --mutations`, then
`lake build LeanNative.Proofs.AxiomAudit`. The first command builds the
compiler and proof dependencies, emits LLVM from `LeanNative/Tests/RV32Buffers.lean`,
links the fixture adapter with Clang/LLD 18 LTO for RV32IM and compares the
checked symbol images to `LeanNative/Proofs/RV32BufferImages.lean`. `--write`
refreshes them only after kernel checking. `--no-build` skips the Lake build but
still elaborates the source afresh. CI checks both the four-argument symbols
(unused proof arguments) and their two-argument `___redArg` entries. For each,
Lean must prove rejection of changed load base, store offset and return register;
a tool failure is not rejection. The second command replays the
committed proofs and semantic counterexamples without invoking LLVM.

`RV32Buffers.placed_correct` quantifies over any `Kernel last` with a proof
of `Copies last fn` and a successful `checkImage`. `rv32_buffer` proves both
for unrolled `ByteArray.get`/`set` prefixes of 1, 2 and 4 bytes. `Copies`
is a source-only equation on sizes and optional array elements, not a
machine-execution premise. The checker requires a four-byte aligned, full-word,
nonwrapping image ending exactly at return. `checkCopy_loaded` transports
the checks to any surrounding fetch map containing those bytes, preserving
decoder priority. `Implements` also provides an isolated loading witness.
`Placed` retains all placement facts and the source equation even for arrays
too large to coexist on RV32. Only the execution guarantee requires a realizable
caller. `suffix_clobber` and `partial_prefix` distinguish the second byte on
two-byte arrays while the first byte matches.

`Placed.failure` characterizes modeled failure on any loaded mapping with
disjoint nonwrapping prefix ranges: the run returns `none` exactly when a
source read or destination write is denied. `RV32CopyDenied.first_denied`
identifies the first such index, proves the preceding prefix and frame, and
distinguishes a denied load from a successful load followed by a denied store.
Earlier stores can already have occurred. There is no rollback or claim about
physical trap delivery. `second_store_denied` applies the result to the linked
two-byte copy. `RV32Permissions.run_frame`, `run_widen` and `code_preserved`
apply to any successful run, including stack and word transfers: nonwritable
bytes are unchanged and widening permissions reproduces the same run. Code
preservation still requires the mapped bytes to remain nonwritable.

The caller supplies disjoint, nonwrapping flat byte regions representing the
entire arrays, with destination in a0 and source in a1. Only the copied prefix
must be readable at source and writable at destination. All other incoming
registers are arbitrary. The final destination represents the named Lean result,
including its original length and unchanged suffix. The source remains represented.
The theorem also retains the frame, masked return, exact step count and conditional
code preservation above. `wrong_definition` and `wrong_store` refute `Implements`
itself on a concrete nonempty input, even when the shifted store is permitted.

For code-protected use, specialize `Implements.protected_run`, not just the
masked-return model. It requires a four-byte aligned link and `CodeBacked`
for the entire supplied fetch map at entry. It proves exact return, continued
code backing, and absence of every written address from that map. Include
caller and sibling code in the map to protect them. `protected_example`
instantiates these premises on the linked one-byte function with an extra
instruction at the return address, a read-only source and write-only output.
It does not prove execution of that caller instruction or MPU configuration.

This is a dedicated freestanding ABI, **not** Lean heap-object or reference-count
compatibility. The destination must be available for in-place update. Sizes and
bounds proofs are logical inputs, not checked by the machine. The test-only
`scripts/rv32_flat_buffers.ll` treats constants as untagged offsets (truncating
to 32 bits), not managed tagged Nats. Only borrowed reads and in-place writes
are covered, not boxed wrappers, reference counting, `uget` or `uset`.
Only interleaved pairs at offsets 0 through 2047 are recognized, not batched
loads. Never link this into a managed runtime. The
adapter, RV64 IR retargeting, LTO and linker need not be correct for the
theorem: the final symbol bytes are checked independently. Source/module identity,
ELF extraction, actual loading, platform permissions and ISA fidelity remain
boundaries. This does not yet cover dynamic lengths, loops or the signer.
