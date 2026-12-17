# Wave Next-3: Perceus translation validation and constructor memory

Repository: lfglabs-dev/lean-native, base `b0d32bc8754f4982c6f6bda44d9a2096a4869e87`.

## Claim

`perceusCert_sound` quantifies over the input environment, heap, source declaration, target trace and impure program. For each accepted input the pure evaluator returns a tree, and the trace expanded to impure LCNF satisfies `LCNFEval` with that tree as its return observation. Acceptance is per input. The source language models straight-line object constructors, small scalar boxing and unboxing, and return. It does not certify arbitrary elaboration or all inputs from a single run.

`replayPerceus` carries a multiset of ownership credits. Roots and incoming heap edges contribute to `liveWeight`; the check requires no more credits than the cell's reference count. An increment produces a credit. A decrement, constructor argument or reset consumes one. A reset token is local to the adjacent reuse operation. Exclusive reset releases the fields before overwriting the cell, while shared reset decrements and allocates afresh.

## Runtime observation

`HeapMemS` places the 32-bit count at offset 0, unconstrained `m_cs_sz` at 4..5, arity at 6, tag at 7 and object fields at `8 + 8*i`. Lean 4.36 `LEAN_MIMALLOC` leaves those two bytes uninitialized; the model preserves arbitrary concrete values. Successful constructor lowering implies tag below 245 and arity below 256. Scalars follow the object fields.

`parsed_obj_shims` discharges `ObjShims` for the parsed normalized module. `sipRoundBoxed_parsed_runtime` instantiates the emitted boxed wrapper for all pairs of UInt64 inputs with related memory, heap invariants, allocation space and sufficient execution fuel. It observes termination, the result tree, the pointer relation and final memory correspondence.

`ParsedObjRuntime` verifies parsed LLVM IR modeling `<lean/lean.h>` inline `lean_set_st_header`, `lean_alloc_ctor` and the single-threaded `lean_dec_ref` fast path against an axiomatized `@lean_alloc_object(i64)` fresh-block contract realized by a bump allocator. The wrapper uses `execBlockBy` with a restricted instruction-sequence interpreter, mathematical byte addresses, a bounded cold-release model and concrete scalar helpers.

Heap stays L2 (`gap-boxed-shim-interproc-bytemem`). `runtime/lean_native_rt.c` forwards to `libleanshared` at link time. General LLVM equivalence, linked allocation and RC including recursive multi-field `lean_del_object`, concurrency and persistent objects are outside the proof.

## Regression controls

`replay_countPtr_le_rc` bounds all live owner occurrences per address at each successful replay entry. Input names must be distinct. For `let y := x; dec x; use y`, the spec lock rejects two roots at RC 1 before decrement and accepts them at RC 2.

`WaveNext3PerceusSpecLock` checks the type of the soundness and parsed-shim claims, the byte sequence of a nonzero header, and the lowering limit. `PerceusExamples` checks the reused address, the surviving shared cell, fresh allocation, boxing, and rejection of use after decrement, undercounted aliases and an invalid unbox. `AxiomAudit` checks the transitive proof dependencies.
