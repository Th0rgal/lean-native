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

**Boundary.** The model uses the same predicate for data reads and writes,
immutable instruction fetch, modular addresses and ordinary byte memory.
No MMIO, interrupt, protection-domain, code/data separation or trap semantics
are established. This is a reusable block rule, not yet a compiler theorem
for a Lean array primitive, a copy loop, or a full ABI-preserving function.

**Reproduce.** `lake build LeanNative.Proofs.AxiomAudit` checks the general
theorems, a concrete LBU/SB pair and a store-base alias for every memory and
permission map. Mutants cover a mismatched source, x0 temporary, truncation
and odd instruction PC. The positive fixture corresponds to `lbu a2,0(a1)`
followed by `sb a2,0(a0)`; no assembler correctness premise is used.
