# RV32 byte transfer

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
