# Tagged natural countdown

## Contract

This isolated experiment leaves production compilation unchanged. A candidate adds a prefix to one function while retaining its original blocks. The entry guard examines the low bit of the first argument's pointer image. The second argument is a 64-bit accumulator. The prefix contains no calls.

For an accepted candidate, let `step` be the supplied word expression. In the evaluator the scalar result satisfies

```text
F(0, a)     = a
F(n + 1, a) = F(n, step(a, UInt64.ofNat n))
```

All arithmetic wraps at 64 bits. Shift counts are masked with 63. The scalar case requires a tagged input word `2*n+1` with `n < 2^63`. On an even word the guard transfers to the original entry block. Its incoming state retains both argument values, memory and globals. The predecessor label changes and the guard binds registers under the reserved `cd.` prefix.

## Proved in Lean

| Question | Declaration under `LeanNative` | File under `LeanNative/` |
|---|---|---|
| Does an accepted splice return the source result on tagged scalar inputs given fold equality and initialized globals? | `Countdown.Composition.splice_exec_source` | `Proofs/Countdown/Composition.lean` |
| What does function acceptance fix? | `Countdown.check_true_facts`, `Countdown.check_true_params_distinct` | `Backend/CountdownTarget.lean` |
| What does module reconstruction preserve? | `CountdownSplice.splice_accept_shape`, `CountdownSplice.splice_refusal_bytes` | `Backend/CountdownSplice.lean` |
| Do generated instructions implement the word expression? | `Countdown.countdown_body_correct` | `Proofs/Countdown/Word.lean` |
| Does the loop terminate with the required result? | `Countdown.Fold.loop_fold` | `Proofs/Countdown/Fold.lean` |
| Does the sample source loop equal the candidate fold for every count and seed? | `Countdown.SourceProof.Tests.verified` | `Tests/CountdownSourceProof.lean` |
| Does the sample loop satisfy the fold for the step pinned in the binding test? | `Countdown.Binding.Tests.verified` | `Tests/CountdownBinding.lean` |
| Which branch executes? | `Countdown.Checked.checked_dispatch` | `Proofs/Countdown/Checked.lean` |
| Does argument binding give the same scalar result? | `Countdown.Function.checked_execFn_odd` | `Proofs/Countdown/Function.lean` |
| Does the tagged reference machine agree? | `Countdown.Bridge.bridge_dispatch` | `Proofs/Countdown/Bridge.lean` |

The function theorem requires successful global initialization. Its fuel is `2*n+4+k` for any natural `k`. The bridge compares the block evaluator with the reference machine given at least `n+2` reference steps. The heap and memory conclusions concern their respective models.

## Concrete tests and counterexamples

In [Witness.lean](../LeanNative/Proofs/Countdown/Witness.lean), `Witness.RefinesOn` requires the scalar result at every sufficiently large fuel. It quantifies over seeds, scalar counts and call oracles. This relation is scoped to the LLVM evaluator.

- `witness_refines` and `witness_run_n2` cover an accepted addition step. Counter 2 and seed 0 produce 1.
- `guardMutant_not_refines` refutes a reversed entry predicate. Counter 1 and seed 0 reach the slow sentinel instead of returning 0.
- `bodyMutant_not_refines` refutes a backedge that keeps the old accumulator. Counter 2 and seed 0 return 0 instead of 1.

In `Tests/CountdownExecution.lean`, pointer 5 encodes two iterations. Starting at 8 with XOR of the accumulator and predecessor gives 9 after using predecessors 1 and 0. Reusing the initial counter twice gives 8. The even sentinel on pointer 4096 and seed 71 returns 4025 by subtraction, exposing argument order.

`Tests/CountdownMatch.lean` covers the LNIR0 skeleton and budgets. `Tests/CountdownSplice.lean` exercises reconstruction and the retained function on a parsed fixture. These guards are finite tests. The slow validator admits at most 64 instructions and 64 expanded nodes, a stricter limit than the matcher.

## From source equality to the selected function

`Countdown.Composition.splice_exec_source` connects an accepted module splice to the function selected by symbol in the output module. It requires successful initialization of that module's globals and a proof that the supplied source function equals the fold for the supplied word expression on every count and seed. For tagged scalar inputs, every external oracle and fuel `2*n + 4 + k` with natural `k`, the evaluator returns the source result.

`Tests/CountdownComposition.lean` applies this result to a sample proof and a module whose retained body is a sentinel. It also checks a counterexample. Replacing the step with addition still passes the structural splice check. At count 1 and seed 1 the selected function returns 1 while the source returns 33, refuting the required fold equality. The example covers scalar execution only. It does not derive the word expression from a production compilation.

## Source proof example

The untrusted builder in `Proofs/Countdown/SourceProof.lean` attempts induction on the count with a fixed set of simplification rules. The builder calls the kernel directly before registering the resulting theorem for a specific function and word expression. The sample proof covers all natural counts and UInt64 seeds. The tests exercise a changed base case, a wrong predecessor, an incomplete unfolding list and a changed shift. The builder alone gives no evidence that the compiler emitted the selected expression or that the caller supplied a bounded input.

`Driver/CountdownAttributes.lean` requires two successful matching observations. It rejects `implemented_by` and `extern` on local declarations and any `csimp` replacement for an observed name, including imported operations. The example uses its list of local definitions for unfolding. That list can include generated recursion helpers. It does not certify that every definition belongs to the supported step language.

## Unchecked obligations

- `Driver/CountdownSource.lean` compares fresh observations within a pinned imported environment. It does not authenticate that environment, capture all compiler attributes, or prove that erasure, inlining and rewriting preserved the source.
- `Backend/CountdownMatch.lean` and `Backend/CountdownSlow.lean` perform structural checks. The caller must bind the supplied expression to the original typed declaration, runtime calls, target ABI, annotated module and serialized bytes.
- The model assumes a valid Lean Nat argument and an integral 64-bit pointer image preserving the tag bit. An odd pointer image alone cannot establish Nat provenance.
- The even theorem ends at transfer. The continuation, recursive reentry, heap ownership and native stack bounds need independent evidence.

## Outside scope

There is no machine-code theorem, compiler activation, performance guarantee or claim of improved timings. The C runtime, LLVM optimizer, linker and hardware remain external to the evaluator proof.

## Retained declaration replay

`Proofs/Countdown/Binding.lean` checks a live source snapshot, local impure identity,
owned parameters, recursive callee and self signature. It validates raw ingest before
reconstructing the default DAG proposal and four passes. The retained declaration
must match exactly. The test rejects a second recognizable declaration with different step syntax.
The elaboration test checks the binding. The kernel checks the resulting source fold theorem.
The test supplies a same-environment snapshot and a proposed module. The theorem covers
the source fold only. Authentication of imported definitions, package identity,
actual hybrid classification, emitted bytes and heap execution remain open.

`Binding.replayFrom` runs extraction in a fresh compiler state using the original
environment. The proof environment must independently pass the source snapshot
and dependency checks. The test adds a local compiler rewrite only on the proof
side and requires refusal. On success, the proof builder registers the theorem
in the private proof environment, checks its axioms and audits its dependency cone.
Discard the private environment on any failure. The caller must pin both environments.

## Supported source steps

`Driver/CountdownStepSyntax.lean` checks the pinned elaborator's two-equation
`Nat.brecOn` and `Nat.casesOn` structure. It locates the auxiliary definitions
by their positions in the term. The base returns the seed. The successor permits
word lets before one tail application, with the predecessor used through
`Nat.toUInt64`. A bounded, acyclic source snapshot supplies all local helpers.
Each must take one or more explicit UInt64 arguments and return UInt64. Every
call must be saturated. The syntax check accepts standard UInt64 literals,
addition, subtraction, multiplication, XOR and left shift. The separate source
proof still has to establish the exact argument order, constants and step equality.
Unsupported elaborator shapes are refused. This check is inert.

`Tests/CountdownStepSyntax.lean` covers shared helpers, a changed base, a changed
predecessor, dead division, an imported operation, a non-tail call and a custom
addition instance.

## Observation before lowering

`Driver/CountdownBeforeLowering.lean` accepts a caller-initialized, pinned header
environment. It elaborates a private copy of each parsed definition with the
noncomputable modifier, preserving the original syntax of types and bodies.
It requires empty base, mono and impure LCNF tables. This is a separate observer
for trusted definition-only input with Init imports, limited to 255 commands
including module documentation, and at most 64 distinct requested roots.
The normal compiler still sees the original input. The caller must provide
the matching module name, header and toolchain. The table alone does not
authenticate its origin.

`Binding.replayCaptured` requires exactly one row for module, declaration and
binder zero, then checks the observation against ordinary elaboration and
replays the source theorem. Unsupported input or missing evidence must keep
the original output. No production path calls this diagnostic.

`Tests/CountdownBeforeLowering.lean` checks matching elaborations, stale and
unrelated edits, unsupported input and missing, duplicate or wrong keys.
`Tests/CountdownBinding.lean` checks rejection at the replay boundary.

## Internal scalar reentry

`Function.checked_runCall_odd` covers an internal C-convention call resolving to
the checked function with a tagged scalar predecessor and a word seed. It uses
the caller's current memory and globals, returns the fold in the requested
register and preserves the remaining caller state. The fuel bound is for the
LLVM evaluator. The theorem begins after the runtime calls and the arithmetic
that supply both arguments. It leaves heap representation, generic execution,
ownership and native stack bounds open. The composition test checks destination
replacement, insufficient fuel and a mismatched calling convention.

## External dispatch

`Runtime.wrapper_call` derives the positive-fuel lookup rule from
`Runtime.check` on the module being executed. None of the five required
symbols resolves to an internal function, trap or intrinsic. The result still
depends on the supplied oracle, including its memory update and possible
failure. ABI checking alone gives no equation for a C implementation.
