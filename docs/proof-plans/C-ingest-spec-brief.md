# Spec Brief: big-step semantics for the impure LCNF fragment accepted by `LCNFIngest` (Track C)

- **Status**: implemented in Track C T1. `LeanNative/Semantics/LCNFEval.lean`, `LeanNative/Proofs/Ingest/IngestSoundness.lean`,
  `LeanNative/Proofs/Ingest/IngestSoundFinal.lean`, and `LeanNative/Proofs/Continuity/IngestEmitContinuity.lean` are
  kernel-audited; the §3 amendments below supersede the original statement, and `inc64` is the end-to-end witness
  (`inc64_lcnf_emitted_end_to_end`). Shallow `Code.del` is rejected by `lowerImpureCode` for every fuel and context
  (`del_lcnf_rejected_both`).
- **Base**: `main @ d71361f75ecc05f85baf85a19bc164287efac83b`, Lean `v4.36.0`.
- **Relation to [`C-ingest.md`](C-ingest.md) (#61)**: that plan puts an evaluator in the unprotected
  `LeanNative/Certs/LCNFSem.lean` and checks ingest only on finitely many input vectors. This brief proposes
  the source semantics as a *reviewed specification* under `Semantics/`, with a universal `ingest_sound`.
  The #61 vector checker can stay as a cheap smoke test. See §7, item 6.
- **Covered code**: `LeanNative/IR/LCNFIngest.lean` (`lowerImpureCode`, `lowerImpureDecl`,
  `ingestLocalImpureModule`), `LeanNative/Semantics/{HeapAndPrim,OmniEval,Equiv,Wave1Specs}.lean`.
- **Owner**: Lean-Native Prover mission (Thomas's autonomous proof campaign).

### Spec Brief
- **Reason**: `spec:bug-gap`. `LCNFIngest` has no stated source semantics, so `WAVE1B_LNIR0_OMNIEVAL.md` can
  only claim "1-to-1" lowering through fixed witnesses (`sampleImpureAddOneLCNF_lowers_1to1`). No theorem
  says what an ingested `LNIR0.Decl` must compute.
- **Property & concrete harm prevented**: for every impure LCNF declaration in the fragment below that
  `lowerImpureDecl` accepts, each outcome the lowered `LNIR0` body can reach under `OmniEval` is an outcome
  the LCNF source allows. This catches a mis-mapped primitive (for example `UInt64.sub` lowered as `.add`),
  a wrong constructor tag or scalar offset, a dropped `inc`/`dec`, or a mis-erased world token.
- **Assumptions & out-of-scope**: the LCNF model itself is trusted to match Lean 4.36's real impure IR and
  `EmitC`/`lean.h` behaviour (see §5). `Float`, `str` literals, large `Nat` literals and `unsafe` declarations
  are already rejected by ingest. Closures (`pap`, applied `fvar`) are deferred to phase 2.
- **Positive witness**: `sampleImpureAddOneLCNF` (`inc64`). `LCNFEval` proves the result is `x + 1` from
  Lean's own `UInt64.add`, and `ingest_sound` then yields today's `loweredInc64_omni_sound` postcondition.

## 1. Accepted fragment, as a predicate

The new file adds `def InFragment : Lean.Compiler.LCNF.Code .impure → Bool` (fuel-bounded, total), lifted
to declarations by `DeclInFragment d := d.safe ∧ d.value = .code c ∧ InFragment c`. It accepts exactly:

| LCNF construct | Accepted when | Ingest image |
| :--- | :--- | :--- |
| `let _ := .lit (.uintN v / .usize v)` | always | `letLit (.word …)` |
| `let _ := .lit (.nat n)` | `n < 2^31` | `letLit (.imm n)` |
| `let _ := .erased` | always | `letLit (.imm 0)` |
| `oproj i x`, `uproj i x`, `sproj n off x` | `sproj` destination type is a word scalar | `letOp (.projObj / .projScalar)` |
| `ctor c args` | object-typed result. `Bool.false/true` gives `.word .i8`. Nullary gives `.imm cidx` | `letLit` / `alloc` (with zero scalar padding) |
| `reset n x`, `reuse x c u args` | every `reset` token is used only by `reuse`/`dec`/`del` (`ResetDisciplined`, see §4) | `letOp .copy` + `reuse` |
| `box ty x`, `unbox x`, `isShared x` | word scalar types | `letOp .box/.unbox/.isShared` or 64-bit `alloc`/`projScalar 0` |
| `fap f args` | `f` is one of the `matchScalarPrimOp?` intrinsics, a local declaration, a `matchRuntimeShimFap?` runtime function, a callee in the `CalleeInfo` table, or a nullary constant | `letOp` (prims) or `call` |
| `inc x n`, `dec x n`, `del x` | always (`check`/`persistent`/`objs?` flags are ignored, as ingest does) | `rcInc` / `rcDec` |
| `oset`, `uset`, `sset` (word types), `setTag` | always | `call lean_native_rt_ctor_set*` |
| `cases`, `jp`, `jmp`, `return`, `unreach` | always | same constructor |

**Phase 2 (excluded in phase 1)**: `pap f args` and `fvar f args` with `args ≠ []`. These would reuse
`Wave1Specs.ClosureApplySpec` and `allocClosure`. `InFragment` is a strict sub-predicate of "ingest returns
`.ok`". The theorem in §3 assumes both, so it never claims anything for an excluded construct.

## 2. Big-step semantics (same style as `OmniEval`)

New file `LeanNative/Semantics/LCNFEval.lean`, namespace `LeanNative.Semantics.LCNFImpure`. It does not
declare anything in the `LCNF` namespace, and it lives under `Semantics/` because `LeanNative/Proofs/**`
forbids new `inductive` declarations and the `LCNF` namespace (`turbo-lean.toml` `path_rules`).

```lean
abbrev LEnv   := List (Lean.FVarId × Val)          -- same `Val` / `Heap` as HeapAndPrim
inductive LJPEntry | mk (id : Lean.FVarId) (params : List (Param .impure)) (capEnv : LEnv)
                        (capJps : List LJPEntry) (body : Code .impure)
structure LProg where
  decls   : List (Decl .impure)
  extCall : Lean.Name → List Val → Heap → (Val → Heap → Prop) → Prop   -- non-local callees, keyed by Lean name

inductive LCNFEval (prog : LProg) : LEnv → List LJPEntry → Heap → Code .impure → (Val → Heap → Prop) → Prop
```

It is a Charguéraud omni-semantics with the same reading as `OmniEval`. `LCNFEval prog ρ jps h c Q` means
that running `c` hits no UB, terminates, and every reachable `(v, h')` has `valWellFormed h' v ∧ Q v h'`.
`unreach` has no rule. One rule per construct in §1, defined from Lean's runtime and not from
`evalPrimOp`, so the semantics does not restate ingest:

- **Scalar `fap`**: `lcnfScalarFap : Lean.Name → List Val → Option Val` is defined by Lean's own core
  functions on `BitVec` (`(UInt64.ofBitVec a + UInt64.ofBitVec b).toBitVec`, `UInt64.decLt` gives `.word .i8 0/1`,
  `UInt64.div x 0 = 0`, shift amounts taken mod width, and so on). Agreement with `evalPrimOp` is a *lemma*
  to prove, not a definition. This keeps `reject_definitional_lowering_tautology` satisfied.
- **Heap**: `ctor` uses `heapAlloc` (nullary gives `.imm cidx`, Bool gives `.word .i8`). `inc`/`dec`/`del` use
  `heapRcInc`/`heapRcDec`. `oset`/`uset`/`sset`/`setTag` use `Wave1Specs.heapObjSet`/`heapScalarSet`/`heapTagSet`.
- **`reset`/`reuse` follow `EmitC.emitReset`/`emitReuse`**: `reset n x` releases the `n` object fields if
  `x` is exclusive (`rc = 1`) and binds the token to `x`. Otherwise it decrements `x` and binds `.imm 0`.
  `reuse tok c args` allocates when `tok` is a scalar and rewrites in place otherwise.
- **Calls**: a local `fap` looks up `prog.decls` by name, binds the params (`lcVoid` gives `.unit`, `.erased`
  gives `.imm 0`) and is nested exactly like `OmniEval.callInternal` (`Qmid`). A non-local `fap` uses
  `prog.extCall name args`.
- **Join points**: `jp`/`jmp` capture lexically through `LJPEntry`, copying `OmniEval.{jp,jmp}`.
- **`cases`**: on an object scrutinee, match `ctorAlt info` against the cell tag or `.imm` tag. On a scalar
  scrutinee, match against `.word s cidx`. If no tag matches, take the `default` branch.

The usual meta lemmas come with it: `LCNFEval.mono`, plus `nonempty`/`conj` under `ExternSerial`/`ExternDet`
analogues. Every new definition gets a positive witness and a refuted mutant, as `CONTRIBUTING.md` §4 requires.

## 3. Correspondence and target theorem

The value and heap model is **shared** (`Val`, `Heap`, `HeapObj` from `HeapAndPrim`), so the only
correspondence is on variables, world tokens and pending resets:

- `VarRel (vars : List (FVarId × VarId × LNIRType)) ρ env`: for every `(fv, vid, ty) ∈ vars` with `ty ≠ .unit`,
  `ρ.lookup fv = env.lookup? vid`. The relation uses the `IngestCtx.vars` table that ingest itself threads.
- World tokens: `lcVoid` params and arguments are `.unit` in LCNF and are erased in `LNIR0`, matching
  `Wave1Specs.eraseWorldParams`.
- `HeapRel P hL hN`: equality, except at the addresses `P` of live reset tokens. There `hN` still holds the
  children that `hL` already released (`hN = release P hL`, see §4).
- `OracleAgree callees prog.extCall progN.extCall`: (a) each LCNF callee `f` with `CalleeInfo` agrees with
  `progN.extCall info.sym (keepArgs info.keep args)`, or with the `lean_native_rt_*` shim symbol. (b) The six
  `lean_native_rt_ctor_set*` shims implement `heapObjSet`/`heapScalarSet`/`heapTagSet` (`exclusive*Contract`).
  (c) The `__lnir_const_*` wrappers return the constant's value.

```lean
theorem ingest_sound
    (lp : LProg) (m : LNIR0.Module) (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo))
    (progN : ProgEnv) (hprog : progN.decls = m.decls)
    (hfrag : ∀ d ∈ lp.decls, DeclInFragment d)
    (hmod  : ∀ d ∈ lp.decls, ∃ dN ∈ m.decls, lowerImpureDecl d pkgPfx 16384 callees = .ok dN)
    (hsym  : MangleInjective pkgPfx (lp.decls.map (·.name)))
    (hor   : OracleAgree callees lp.extCall progN.extCall)
    (d : Decl .impure) (hd : d ∈ lp.decls) (dN : LNIR0.Decl)
    (hlow  : lowerImpureDecl d pkgPfx 16384 callees = .ok dN)
    (args : List Val) (h : Heap) (roots : List Addr) (Q : Val → Heap → Prop)
    (hQ : ObsClosed roots Q) :
    LCNFEval lp (bindL d.params args) [] h (codeOf d) Q →
    ∃ envN, bindParamList dN.params (eraseWorld d.params args) [] = some envN ∧
      OmniEval progN envN [] h dN.body Q
```

The proof goes by induction on the `LCNFEval` derivation, generalized over `IngestCtx`, `VarRel` and `HeapRel`.
Recursion and mutual recursion are handled by the derivation being finite, so no fuel argument appears in the
statement. The theorem lives in `LeanNative/Proofs/IngestSoundness.lean` (no `inductive` declarations, no
`LCNF` namespace). It plugs into Track D as `IngestSound`, and `pipeline_sound` composes it with
`RefinesOn.trans` (A) and lowering (B).

## 4. The hardest obligation: `reset` timing

Lean releases children at `reset` (`lean_ctor_release`), but ingest lowers `reset` to `.copy`, and
`heapReuse` drops the children at `reuse`. Between the two, the heaps differ by exactly those references.
The proposal is `HeapRel P` with lemmas that every in-fragment instruction preserves it. The one
instruction that can observe the gap is `isShared`/`cases` on a released child, and `ResetDisciplined`
excludes it. If this proves too costly, there are two non-weakening alternatives, and Thomas picks one:
**(a)** narrow `ResetDisciplined` to "no instruction between `reset` and its `reuse`/`del` reads or
decrements a child of the token". **(b)** Change ingest to lower `reset` faithfully, as an `isShared` guard
plus explicit child `rcDec`s, in a separate mechanical PR.

## 5. What stays trusted

- **Fidelity of `LCNFEval` to Lean 4.36's real impure IR**: that `toImpure` produces the `Code .impure` we
  read from `impureExt`, and that `EmitC` + `lean.h` implement exactly the rules in §2. This includes the
  `reset`/`reuse` reading, erased arguments as `lean_box(0)`, and 64-bit box/unbox through a `tag 0` cell.
  This is the same TCB line `TRUSTED.md` already states for the LCNF compiler frontend and runtime. No
  `TRUSTED.md` edit is needed for the semantics file. The `TRUSTED.md` line-lock for the new file is added
  by the implementation PR.
- **`CalleeInfo` produced in `CoreM` by `calleeInfo?`**: the table is a theorem parameter, and its agreement
  with the real C symbols stays under the existing "Nullary constant reads and project FFI calls" entry.
- **The runtime shims' C behaviour**: `OracleAgree` is a hypothesis, and its discharge against
  `runtime/lean_native_rt.c` stays trusted as it is today.

## 6. Fallback: per-run translation validation

If the inductive proof over `lowerImpureCode` is too costly (fuel and `IngestCtx` threading, `ctorFields`
padding), the fallback is a checker `checkIngest : Decl .impure → LNIR0.Decl → IngestCert → Bool`. The
certificate is the final `FVarId ↦ VarId/JoinPointId` table plus the list of reset pairs. We would prove
`checkIngest_sound : checkIngest d dN cert = true → ` *(conclusion of `ingest_sound` for `d`, `dN`)* once,
by structural induction on the LCNF code, and run the check on every ingested declaration at
`backend-plan`/`build-exe` time. A failed check makes the declaration a stock fallback, so
`fully_proved_closure` stays honest. This still needs `LCNFEval` from §2, but it moves the proof off the
ingest implementation and onto a small checker. The semantics file is therefore required on both routes,
which is why this brief comes first.

## 7. Decisions requested from `@Th0rgal`

1. Approve `LeanNative/Semantics/LCNFEval.lean` as a new protected file (namespace `LeanNative.Semantics.LCNFImpure`).
2. Choose between sharing `Val`/`Heap` with `HeapAndPrim` (proposed; it keeps the heap correspondence near
   identity) and a separate LCNF object model (more independent, but much more proof work).
3. Choose how to handle `reset` timing: the `HeapRel` route, (a) or (b) in §4.
4. Confirm closures (`pap`, applied `fvar`) are phase 2.
5. Route: the full inductive proof (§3), or translation validation (§6) first.
6. Where the LCNF semantics lives: reviewed and frozen under `Semantics/` (this brief), or unprotected under
   `Certs/LCNFSem.lean` as `C-ingest.md` (#61) plans. If this brief is accepted, `C-ingest.md` and `BOARD.md`
   should be updated in a follow-up docs PR.

## §3 amendment (2026-12-11, Track C stream C4; decisions by Thomas)

The §3 statement is **false as written**. Two checked counterexamples are in
`LeanNative/Proofs/Ingest/IngestUnfoldCexCall.lean`. Each comes as one bundled theorem: every hypothesis of §3
that is defined holds, `LCNFEval` runs the declaration, and no `OmniEval` run of its lowering exists for any
entry environment.

- **(a) Untabled external callee, `cexCall_refutes`.** `def main : Obj := let x := g; return x`, where `g` is
  neither local nor in `callees` (`callees = []`). Ingest emits `call (mangleDeclName "" g) []`. `OracleAgree`
  only constrains tabled callees and the `ctor_set*` shims, so `progN.extCall` may reject that symbol while
  accepting every shim. LCNF runs `main` through `fapExt`, and `OmniEval` is stuck.
- **(b) `find?` capture, `cexB_refutes`.** `def h (p) := return p` and `def main (p) := let x := h p; return x`,
  with `m.decls = [junk "l_h" (no params), main', h']`. `hmod` only says each lowering is *somewhere* in
  `m.decls`, and `OmniEval.callInternal` takes the first `find?` hit (`junk`), whose parameter binding fails.

**Amended hypotheses.** All are defined in `LeanNative/Proofs/Ingest/IngestUnfoldHyp.lean`, and all are `Bool`
or computable equations that ingest's pipeline can evaluate:

```lean
(hcov  : ∀ d ∈ lp.decls, CalleesCovered lp.decls callees d = true)     -- next to hfrag
(hmod  : ingestDecls pkgPfx callees lp.decls = .ok m.decls)             -- replaces the old hmod
(hsym  : MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true) -- callees added
```

- `CalleesCovered decls callees d`: every `fap`/`pap` target in `d`'s body (`collectCalleeNames 16384`) is one
  of three things:
  - a `matchScalarPrimOp?` intrinsic;
  - an *untabled* local declaration with parameters (LCNF `fapLocal`, ingest's mangled call);
  - a *tabled* local declaration `d` with parameters whose entry passes `localTabledOK d info` (not `@[extern]`,
    `keep` = `d`'s non-`lcVoid` parameters, `arity` = parameter count), i.e. the entry `calleeInfo?` computes
    from `d`'s own signature. Ingest lowers it through the table, and the result is the internal call of `d`
    (`tabledLocal_callSym`, below);
  - a *tabled* name with no local declaration with parameters (LCNF `fapExt`, ingest's `CalleeInfo` call or
    `__lnir_const_*` read, both governed by `OracleAgree` (a)/(c)).

  `matchRuntimeShimFap?` names (`Nat.add`, `Array.size`, …) are **not** covered unless tabled. `OracleAgree`
  says nothing about `lean_native_rt_nat_add` and the like, so admitting them reopens (a). Admitting them
  later would need a checked shim clause added to `OracleAgree`.
- `ingestDecls pkgPfx callees ds := (ds.filter (!·.params.isEmpty)).mapM (lowerImpureDecl · pkgPfx 16384 callees)`
  is the pure core of `ingestLocalImpureModule`. `m` is ingest's own output for the declarations with
  parameters, in order. Nullary declarations are data (`constReads`), as in ingest.
- `MangleInjective pkgPfx names callees` holds when:
  - the mangled names are `Nodup`;
  - a tabled non-extern callee whose name is a declaration name calls exactly its own mangled name
    (`calleeCallSym info = mangleDeclName pkgPfx fn`, which is what real ingest produces);
  - every other tabled callee's `calleeCallSym` is no declaration name, and the `constReadSym sym` of a nullary
    non-extern callee is no declaration name;
  - no declaration name starts with `lean_native_rt_`.

  Proven consequences: `ingestDecls_find` (a local callee's mangled name finds exactly its lowering),
  `ingestDecls_find_none` with `mangleInjective_callSym`/`mangleInjective_shim` (tabled and shim symbols miss
  `m.decls`, so `callExtern` applies), `tabledLocal_callSym` (a tabled local callee's call symbol is its mangled
  name and finds exactly its lowering), `localTabledOK_keep_all` (with no `lcVoid` parameter, `keepArgs info.keep`
  keeps every argument), and witnesses `mangleInjective_main` / `mangleInjective_dup_refuted`.
- `codeOf d` is `c` for `d.value = .code c`. `DeclInFragment` already forces `.code`.

**Rejections, proved.** `cexCall_not_covered : CalleesCovered lpC.decls [] declF = false` (by `decide`) and
`cexB_rejected : ingestDecls "" [] lpB.decls ≠ .ok mB.decls`, since ingest's output is `[main', h']`
(`cexB_ingestDecls`). The honest program is accepted (`cexB_covered`).

**Why this is a restriction, not a weakening.** The conclusion is unchanged. Each new premise is decidable
from the program, the module and the callee table, all of which ingest already has. None of them is a
semantic assumption about `extCall`, the heap or the runtime, and `OracleAgree` is not extended. They only
shrink the set of (program, module) pairs the theorem talks about, to those ingest really produces and whose
call targets the existing oracle hypotheses already cover. The pipeline can check them per module and fall
back to stock for any module that fails.

**Tabled local callees (decision (3), resolved).** Real ingest tables local callees too, with
`sym = mangleDeclName pkgPfx fn`. Both checks accept them now (`CexCall.tabledLocal_covered`,
`tabledLocal_mangleInjective`, `tabledLocal_frag` for the self-recursive
`def main (p) := let x := main p; return x` with `main` tabled as real ingest tables it). For that program the
tabled lowering equals the untabled one (`tabledLocal_lower_same`, by `rfl`). In general the two lowerings
differ only in the argument list (`keepArgs info.keep ids` vs `stripWorldArgs ctx ids`). With no `lcVoid`
parameter and no `unit` argument both are `ids` (`localTabledOK_keep_all`, `stripWorldArgs_noUnit`). With world
tokens they agree when the argument classes match the parameter classes, which is the call-site clause below.
Rejected, proved: a tabled local with a foreign symbol (`tabledLocal_foreign_rejected`, its call would leave the
module and fall to `OracleAgree`, which says nothing about `fapLocal`), and an entry whose `keep` is not the
callee's own (`tabledLocal_badKeep_rejected`).

**Open (C1 STREAMS note).** Argument classes at call sites (a world token passed where the callee expects a
value, or the reverse) are not checked per declaration. This needs a checked call-site clause in
`CalleesCovered` (argument erasure pattern = callee's `eraseWorld` pattern), to be added with the call case.

**Open, needs a decision (C4, checked counterexample).** `IngestUnfoldCexConf.cexA_refutes` shows the problem with
`def main (x : UInt8) : UInt8 := cases x | C(cidx 0) => return x` called with `args = [lean_box 0]`. The declaration
is in C1's typed `DeclInFragment` and satisfies every amended hypothesis above, `LCNFEval` takes the alternative, and
the lowering `cases 0 [litAlt (.word .i8 0) (ret 0)] none` is stuck. `ingest_sound` therefore needs a precondition
that the entry values conform:
- each argument conforms to its parameter's class: a word of the parameter's width for a scalar, `ptr`/`imm` for
  an object, `unit` for `lcVoid`;
- object fields in the initial heap are objects, which matters for `oproj` results.

This is an input typing precondition, not an oracle or trust assumption. With the conforming argument
`.word .i8 0`, the lowering runs (`cexA_conforming_ok`). C1's `LCNFConform` invariant is meant to supply it.
