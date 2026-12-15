# Scalar translation validation

**Input.** A named `UInt32 → UInt32 → UInt32` Lean definition and an isolated
linked function image at its entry PC. The input arguments are a0 and a1.
The source is trusted project code, not an untrusted Lean plugin or tactic.

**Replay audit.** Each generated proof root must pass `Lean.collectAxioms`
with only `propext` and `Quot.sound`, then `auditExecutableCone` checks
reachable declarations outside the toolchain. Lean 4.36 can expose a partial
helper as an opaque constant, so the replay also checks the safety flag of
its `Compiler.mkUnsafeRecName` companion. A regression uses an unused call
through a two-hop import that previously passed the axiom check alone.
This does not validate `extern`, `implemented_by`, plugins or the compiler's
runtime substitutions. The repository-wide kernel audit uses the same walk
without the additional executable-companion check.

**Guarantee.** `RV32Scalar.compile_correct` proves a validated expression for
arbitrary decoded straight-line blocks. `source_correct` connects a successful
`inferImage` and an all-register-file equation to `Implements` for the actual
Lean definition. `rv32_scalar` reconstructs the expression and proves both
obligations. Inference alone does not certify the source. No compiler pass
preservation premise is used. Each straight-line proof fixes a positive instruction
count independent of input, quantifies over all data memories and writable
policies, returns to `ra & ~1` with a0 equal to the source result, leaves data
unchanged and preserves every register except x5-7, x10-17 and x28-31.
`Refines.loaded` lifts this result to any surrounding instruction mapping
containing the bytes, even for an entry inside the image. It specializes to
denied data access to recover a register-only run, extends instruction fetch,
then lifts back to arbitrary data permissions. `Implements.loaded` specializes
this argument to the function entry.

**Placement and return.** The driver additionally proves `Placed` for every
symbol. `image_loaded` constructs a witness to `Loaded` from the nonwrapping
extent, and `loaded_iff_bytes` characterizes arbitrary mappings pointwise.
`Placed` checks entry alignment, the extent bound, and `widthCheck`: even
length with RVC, otherwise full words with 32-bit instruction length tags.
The RVC flag comes from the ELF, not a hardware capability probe.
`AbiReturns` requires a caller link address aligned to two bytes with RVC or
four without it, then proves return to that exact address and preservation
of architectural register reads (x0 always reads zero). The underlying
`Bounded` result is retained for every register file, including odd or
misaligned links. Its masked PC is only a model result: e.g. ra = 2 does
not satisfy the RV32IM caller condition. The raw backing cell for x0 is
not an extra architectural register.

**Admission.** `scan` uses the existing mixed-width decoder. Only checked ALU
assignments to caller temporaries and a final `jalr x0,ra,0` or `c.jr ra` are
admitted. The symbol extent must end at this return without wrapping. Loads,
spills and calls are not admitted. The arithmetic proof handles
definitional equality, congruence, associative/commutative normalization and
variable shift counts modulo 32, not arbitrary
algebraic equivalence. Failure is inconclusive, never acceptance.

**Control flow.** `rv32_validate` proves `BoundedImplements` for straight-line
leaves or one BLTU/BGEU, BEQ/BNE or C.BEQZ/C.BNEZ decision with a scalar
prefix and two straight-line successors. The decoded kind determines the
fall-through width for both successors and extent checking. Run
`python3 -B scripts/test_rv32_conditional.py` to relink four conditional
definitions in RV32IM and RV32IMC and refute flipped equality branch polarity
using `FirstExit.unique` on each extracted image.
`branch_correct` composes bounded runs with a uniform bound of one plus the
larger successor bound. The positive step count can depend on registers, not
on data or permissions. This is not a constant-time guarantee. The result
includes both unconditional isolated execution and execution in any loaded
mapping. `branch_source_correct` checks the decoded predicate, both paths,
and the all-input equation to the named definition. The scanner can propose
a decision but cannot certify it. The target must be the fall-through return
or the first instruction after it; the taken return ends the symbol.
`Bounded.prepend` composes any validated register-only block with a bounded
continuation. `prefix_source_correct` checks that block and both paths against
one image and evaluates the decision in the symbolic post-prefix registers.
This branch rule does not handle joins into other blocks or nested decisions.

**Counted recursion.** `counted_source_correct` accepts a separate loop shape:
a BEQZ on a1 to the return, a scalar body, BNEZ on a1 back
to the body, then `jalr x0,ra,0` or `c.jr ra`. Either branch can independently
use its compressed form. `checkCounted` validates both destinations,
the complete extent, the register frame and the symbolic final counter
expression a1 + 0xffffffff after removing trailing add-zero register copies.
`rerouted_correct` exercises a linked RV32IM assembly regression (not a new
compiler output): the decrement travels through t0 before returning to a1.
`rejects_mutations` checks a decrement by two and a non-identity copy.
`decrements_correct` turns that check into the
modular decrement equation. The tactic unfolds the named source once to
prove the identity at zero and the nonzero recurrence for arbitrary registers.
These are source equations, not assumed properties of a machine run.
`stripCounterCopies_eval` justifies removing additions of zero on either
side of a counter copy, including copies before the decrement. The checker
still requires the normalized final counter to be the original count minus one.
`counted_run` proves by induction that a body of k assignments executes in
exactly `2 + (k + 1) * count.toNat` instructions including guard and return.
This covers zero and the full UInt32 range without unrolling. It is not a
wall-clock bound or support for arbitrary recursion, calls or memory loops.

**Loop setup.** `prefixed_counted_correct` checks a scalar preheader and
the countdown body in the same image. `rv32_validate` finds the recursive
callee through Lean aliases, let bindings and nested wrappers, proves the setup equation on both arguments,
and checks the recurrence independently. `Bounded.prepend` runs the setup
once, including when the transformed count is zero. `seededFold` adds 17
to the accumulator; `boundedHash` XORs it with 42 and masks the count to
eight bits. `wrong_seed` refutes the original specification for a valid
mutated preheader using first-exit uniqueness, not just validator rejection.
`RV32LoopWrappers` reuses the linked loop images to test source dispatch,
including a fixed helper parameter. Helper parameters depending on either
loop input are rejected. These are additional source equivalences, not
claims that a fresh compilation of each wrapper emits the same bytes.

**Reproduce.** Lean 4.36, Linux, LLVM/Clang/LLD 18. From the repository root:

```sh
LEAN_NUM_THREADS=2 lake build lean-native LeanNative.Proofs.AxiomAudit
lake env python3 scripts/check_rv32_scalar.py --elf-out kernels.elf
lake env python3 -B scripts/test_rv32_linked.py kernels.elf
lake env python3 scripts/check_rv32_scalar.py --march rv32imc --elf-out loops.elf \
  mix mix2 product minimum maximum difference cappedSum mixedMax rotate maskedRotate reorder foldDown hashDown seededFold boundedHash
lake env python3 -B scripts/test_rv32_linked.py loops.elf
lake env python3 scripts/check_rv32_scalar.py --march rv32imc \
  --source LeanNative/Tests/RV32Compact.lean --namespace LeanNative.RV32Compact \
  tag page nibble alignDown second shift subtract twice --elf-out compact.elf
lake env python3 -B scripts/test_rv32_linked.py --compact compact.elf
```

For another standalone file `Example.lean` defining `Example.blend` use
`lake env python3 scripts/check_rv32_scalar.py --source Example.lean --namespace Example blend`.
Use simple alphanumeric identifiers. The driver compiles the original source
with `emit-llvm --arch riscv64`, then retargets the IR to RV32IM/ILP32 with
Clang. This is not a native RV32 frontend or an assertion of layout equivalence.
The script checks file-backed RX segment mapping, symbol extent and bytes,
recompiles the source into a fresh Lean module, runs the same tactic for each
name and uses `Lean.collectAxioms` to reject dependencies other than `propext`
and `Quot.sound` during elaboration. The same guard runs for call, buffer and
copy fixtures. Default mode also compares with
the committed images. `--write` refreshes these only after proof success.
To validate an existing executable, use `--linked-elf kernels.elf mix mix2 product`.
`--project` selects a different root for the named source. This mode checks a
private snapshot, supports compressed instructions when flagged, and does not
run the compiler or establish build provenance. The proof driver requires an
exact fully qualified declaration owned by the nominated module. It rebuilds
project-local Lean imports recursively in an isolated search path, trusting
the installed Lean toolchain and separately built validator. External projects
must not shadow validator or toolchain packages; the repository source cone
under `LeanNative` is restricted to `Tests`. Third-party package imports outside
the project are unsupported. Elan uses the validator's `lean-toolchain`, not
the external root's selection. `python3 -B scripts/test_rv32_source.py` exercises stale helper
objects, a declaration owned by an import and a same-named root definition.

**Static load contract.** Before slicing any symbol, the host checks every
PT_LOAD for equal virtual and physical addresses, ordered disjoint ranges,
file bounds, nonwrapping memory extent, alignment and R/RX/RW permissions.
Only NULL, PHDR, non-executable GNU_STACK and RISC-V attributes are ignored
as metadata. Empty memory ranges, dynamic symbols, dynamic loading and
relocations are unsupported. Selected functions must be global with default
visibility and calling convention. The default assumes a 4096-byte loader
page and rounds each mapping outward to at least its declared alignment;
overlap is forbidden. This does not certify other loader page sizes.
For a bare-metal loader copying exact byte intervals, pass `--byte-loader`
with `--linked-elf`. This permits adjacent .text and .rodata in one page,
not overlapping bytes. Both modes require VMA = LMA; neither models startup
relocation from flash to SRAM. Byte mode is not for a page-remapping loader.
These are host checks, not a proof of a loader. Only named symbol slices
are validated, not the ELF entry point, startup code or remaining text.

**Compressed immediates.** `RV32Block.validate` and `source_correct` now also
cover `c.li`, `c.lui` and signed `c.andi` via two-byte assignments. The compact
suite exercises constants, both mask signs, move, variable shift, subtraction
and strength reduction. It changes five immediates, a destination, the return
register and the ELF compression flag. `agreesAtZero` is a rejection-only
diagnostic before proof search; a match never discharges any proof obligation.
The wrong masks agree at zero but fail the universal proof. Unsupported HINTs
and NOPs remain outside the fragment, not a claim that the ISA traps on them.

**Negative evidence.** `rejected_images` covers a broken opcode, s0 clobber,
bad return, truncation and trailing data. `wrong_operand` changes the shift
from 7 to 6: it is a valid instruction but computes 65 instead of 129 on (1,0).
`rejected_branches` checks out-of-image control flow, a corrupt second return,
trailing bytes and a skipped path. `wrong_direction` reverses the minimum
predicate with a legal BGEU and demonstrates a different result on (1,2).
The linked mutation suite first validates all fifteen symbols, then changes a
multiply operand, return, branch direction, target, saved register, symbol
size, reassociated constant, prefix destination and physical load address independently.
It also corrupts the zero guard, back edge, decrement and accumulator update.
Preheader mutations change the seed, mask or destination, or remove the guard.
The RVC build of the same fifteen kernels separately mutates both compressed
branches, the compressed return register, counter, accumulator, preheader
destination, missing guard and extended loop symbol.
The loop-drop mutations replace recursion with a scalar or one branch. The
driver rejects recursive sources lacking a recognized loop before simplification;
`loop_extent` checks trailing bytes independently. Timeouts and recursion-limit
failures fail the test. Both masked and unmasked variable rotates must
match the optimized negated shift count for all inputs, including counts ≥ 32.
These integration tests exercise the extraction and proof driver; they are
not a proof of ELF parsing.

**Call boundary.** Use `Placed.firstExit` for composition, not `Bounded` alone.
For an aligned return address outside the symbol, every earlier state decodes
the same instruction in the isolated bytes and in the surrounding mapping,
with unchanged data, and has not reached that address. The result and saved
registers hold at first arrival, with one step count for all such mappings.
This does not certify reentrant return links inside the symbol, identify the
last opcode as a particular return encoding, or prove constant time. The raw
existential step count in `Bounded` alone does not exclude execution after
return. `stub_wrong_result` refutes a return-only stub claiming to produce 42.
`FirstExit.unique` proves that two such certificates for the same mapped bytes
and an available external link imply equality of the source functions. In
`reversed_minimum`, automatic validation proves the mutated image implements
`maximum`, so it cannot also implement `minimum`.

**Boundary.** Execution in an external mapping requires `RV32Leaf.Loaded`.
The low-level `validate` and `compile_correct` operate on a modular address
space and do not enforce a nonwrapping ELF extent. Use `Placed` for that
obligation. Retargeting 64-bit LLVM IR does not justify pointer or `USize`
layout on ILP32; validation here concerns two UInt32 arguments and result.
It does not establish ELF parsing, actual loading, Sail or silicon. Trust the
Lean kernel and source interpretation, extraction and symbol binding, immutable
instruction fetch, correct ISA implementation and platform setup. Hardware
needs the used extensions (M for `product`, C for compressed code), executable
memory and a suitably aligned return address (four bytes on RV32IM without C).
The model does not fetch at the return target, model faults, interruptions,
timing or enforce a hardware ABI. See the [dependency graph](../docs/rv32-refinement-graph.md).
