# Track C — `ingest_sound_final`: what is proven, under which hypotheses

Branch `prover/trackC-lcnf-semantics` (PR #228), Lean `v4.36.0`. Files: `LeanNative/Proofs/Ingest/IngestSoundFinal.lean`
(statement), `IngestSoundness.lean` (`ingest_sound`, C4), `IngestSimCallFinal.lean` (call cases, C2),
`IngestSoundWitness.lean` (non-vacuity witness). Every theorem named here is in `AxiomAudit.verifiedTheorems`
(standard axioms only: `propext`, `Classical.choice`, `Quot.sound`). No `sorry`, `native_decide` or new axiom.

This replaces the per-run validator plan of `C-ingest.md`: ingest is proved correct for **all** programs in a
checked fragment, against `LCNFEval`, a semantics of the `.impure` LCNF fragment written for this track
(`LeanNative/Semantics/LCNFEval.lean`, pinned to v4.36.0; it is a model of Lean's compiler IR, not something Lean
publishes, so it is itself a trusted modelling choice).

## The statement

```lean
theorem ingest_sound_final {lp : LProg} {progN : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)}
    (hP : ProgInFragment lp callees = true) (hPF : progSimFrag lp callees = true)
    (hX : ExtResultsConform callees lp.extCall)
    (hO : OracleAgree callees lp.extCall progN.extCall) (hShim : ShimAgree progN)
    (hm : ingestDecls pkgPfx callees lp.decls = .ok progN.decls)
    (hs : MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true)
    {d : Lean.Compiler.LCNF.Decl .impure} (hd : d ∈ lp.decls) {dN : LNIR0.Decl}
    (hlow : lowerImpureDecl d pkgPfx 16384 callees = .ok dN)
    {code : Lean.Compiler.LCNF.Code .impure} (hcode : d.value = .code code)
    {args : List Val} {h : Heap} (hI : InputsConform d args h)
    {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {Q : Val → Heap → Prop} (hev : LCNFEval lp ρ [] h code Q) :
    ∃ envN, bindParamList dN.params args [] = some envN ∧
      OmniEval progN envN [] h dN.body Q ∧
      ∃ r, tclsOf? (retTypeExpr (d.params.size + 4) d.type) = some r ∧
        OmniEval progN envN [] h dN.body (fun v h' => Q v h' ∧ ValConf r v ∧ HeapConf h')
```

Reading: for every declaration `d` of a program in the fragment, if `d` run on conforming inputs satisfies
postcondition `Q` under `LCNFEval` (big-step, omni/angelic-oracle style), then its ingested `LNIR0` body, run on the
same inputs in the ingested module, satisfies `Q` under `OmniEval` (the `LNIR0` semantics Track B lowers from), and
its result conforms to the declared return class with a conforming heap. `ingest_sound_final` is C4's
`ingest_sound` with its two call-case hypotheses discharged: `hLoc := fapLocalSim_holds`, `hExt := fapExtSim_holds`.

## Hypotheses

### Checked clauses (decidable `Bool`s, evaluated on the program; `decide` closes them on concrete inputs)

| Hypothesis | Meaning |
|---|---|
| `ProgInFragment lp callees` | Every declaration is in `DeclInFragment` (`declInFragB`: `safe`, a `.code` body, code-level `InFragment` (which excludes `del`, `pap`, `.fun`), class-typed body `declTyped`, `worldParamsVoid`, `noReuse`, `resetDisciplined`), every call target is covered (`CalleesCovered`: a scalar intrinsic, a local declaration, or a tabled callee) and every call site is class-correct (`declCallsOK`). |
| `progSimFrag lp callees` | Interim restriction checked by C4 (`IngestSimTyped.simFrag`): no world-token (`lcVoid`) binders or parameters, no `reset`/`reuse`/`del`, at most one `default` per `cases`, every non-intrinsic target covered and, when untabled, not named like a runtime shim. |
| `MangleInjective pkgPfx names callees` | Mangled declaration names are pairwise distinct; a tabled non-extern callee that is also a local declaration calls exactly that declaration's mangled name, any other tabled callee's symbol (and nullary const-read symbol) is not a mangled local name; no local mangles to a `lean_native_rt_*` name. |
| `ingestDecls … = .ok progN.decls`, `lowerImpureDecl d … = .ok dN`, `d ∈ lp.decls`, `d.value = .code code` | The module and the declaration are the ones ingest actually produced (ingest is run, not trusted to succeed). |

### Per-run and environment hypotheses (not checkable from the program)

| Hypothesis | Meaning | Status |
|---|---|---|
| `InputsConform d args h` | Entry arguments have the parameters' classes (canonical words of the right width for scalars, `ptr`/`imm` for objects) and the heap's object fields are objects. Input typing, needed: `CexConf` (below). | Per run; satisfiable (witness). |
| `bindL? … = some ρ`, `LCNFEval lp ρ [] h code Q` | The source run being simulated. | Per run. |
| `ExtResultsConform callees lp.extCall` | **FFI boundary.** The LCNF-side extern oracle returns values of the class declared in the callee table and keeps the heap conforming: a C function declared `: UInt64` returns a `uint64_t`, one declared to return an object returns a `lean_object*`. Not provable: it is a property of the C code behind `@[extern]`/`@[export]`. | Trusted (FFI); satisfiable (witness). |
| `OracleAgree callees lp.extCall progN.extCall` | The two oracles agree: (a) every tabled callee behaves on the `LNIR0` side, at `calleeCallSym` on the kept (non-erased) arguments, as on the LCNF side (nullary non-extern constants are read through `__lnir_const_<sym>`); (b)–(e) the `lean_native_rt_ctor_set*` shims perform the `Wave1Specs` field writes. | Environment assumption (C runtime + FFI); satisfiable (witness). |
| `ShimAgree progN` | The `lean_native_rt_ctor_set*` shims are not module declarations and implement `heapObjSet`/`heapScalarSet`/`heapTagSet` at the ingest literals after `evalLit` clamping (what `lean_ctor_set*` do in `lean.h`). | Environment assumption (C runtime); satisfiable (witness). |

Not hypotheses any more: `FapLocalSim` and `FapExtSim` (proved as stated, `IngestSimCallFinal`).

## Non-vacuity (`IngestSoundWitness.lean`)

Program `lp`: C1's `inc64` (`sampleImpureAddOneLCNF`), `callInc a := inc64 a` (local call) and
`callExt a := extAdd2 a` (call of the tabled callee `extAdd2`, C symbol `wit_ext_add2`), `pkgPfx = ""`.

- Checked clauses: `wit_inFrag` (`ProgInFragment`, `decide`), `wit_simFrag` (`progSimFrag`, `decide`),
  `wit_ingest` (`ingestDecls = .ok`, `rfl`), `wit_lower_inc64/_callInc/_callExt` (`lowerImpureDecl = .ok`, `rfl`),
  `wit_mangle` (`MangleInjective`, `decide` once the three names are computed). Caveat: `Lean.Name.mangle` is
  defined through private well-founded helpers (`String.mangleAux`, `checkDisambiguation`) that neither `decide`
  nor the kernel reduces; `mangle_decl` rewrites with their equation lemmas one character at a time
  (`mangle_inc64` etc.). So `MangleInjective` is checkable on real names, but not by bare `decide`.
- Environment: `extL` (`extAdd2 w = w + 2`, heap unchanged) and `extN` (`wit_ext_add2 w = w + 2`, plus `shimN`,
  exactly the field writes `OracleAgree` (b)–(e) and `ShimAgree` ask for). `wit_extConf`, `wit_oracle`, `wit_shim`
  prove the three environment hypotheses for this pair; `wit_inputs_*` give `InputsConform` for every `x : UInt64`
  on the empty heap. `extN_not_vacuous`: `extN` does not accept `False` as the postcondition of the extern, so the
  conclusions below do not come from an oracle that "returns into `False`".
- Conclusions: `wit_sound_inc64`, `wit_sound_callInc` (`OmniEval … (v = x + 1 ∧ heap = {})`, through
  `callInternal`), `wit_sound_callExt` (`v = x + 2`, through `callExtern`).
- No hypothesis was found unsatisfiable. Observation: `OracleAgree` (b) states shim indices unclamped
  (`BitVec.ofNat 64 i`) while `ShimAgree` states them clamped (`i32.clamp`); they coincide for `i < 2^32`. `shimN`
  is their union, so the two are jointly satisfiable, but for a cell with more than `2^32` fields the union lets a
  shim call reach either write. Unifying the two contracts is a C4/C3 follow-up, not a soundness gap of the theorem.

## Excluded, and why (each with its counterexample)

| Excluded | Why | Counterexample (file) | Rejected by |
|---|---|---|---|
| `del x` | `lean_del_object` frees only the cell, so a field projected before `del` stays live. The former `rcDec` translation also freed the field. Ingest now rejects this operation before optimization. | `del_keeps_field`, `del_as_rcDec_stuck`, `del_ingest_rejected` (`LCNFEvalWit`); `lower_del_rejected` (`IngestUnfold`) | `lowerImpureCode`, `normCode`, `InFragment` (in `declInFragB`), `simFrag` |
| `reset` timing | Lean releases the fields at `reset`; ingest's image delays the release to the next `dec tok`, so the window is observable (`isShared` on a child disagrees). Only adjacent reset/dec is simulated (C3's `simH_resetDec*`); a window of heap-free `let`s needs a pending-heap motive. | `cex_reset`, `cex_isShared_lean`, `cex_isShared_ingest`, `cex_window_observable` (`IngestRelHeap`), `cex_window_observable_lcnf` (`IngestRelLCNF`), `resetMutant_rejected` (`IngestRelReset`) | `resetDisciplined`; interim: `simFrag` (no `reset`) |
| `reuse` (R1/R2) | R1: `reuse … (update = false)` keeps the old tag in `LCNFEval` while ingest's `heapReuse` writes the new `cidx`, so a later `cases` picks a different alternative. R2: the in-place path needs token `rc = 1` and well-formed fields in `eraseCell` (C3's faithful branch `prover/trackC-reset-faithful` @ 6c46acc, `simR_reuseInPlace`, not on this branch). | `reuseTagCode`, `reuseTag_only_noReuse`, `reuseTagDecl_rejected` (`LCNFEvalWit`) | `noReuse` (`declInFragB`), `simFrag` |
| two `default`s (`singleDefault`) | `LCNFEval.selectAlt` takes the first default, `lowerAlts` keeps the last. | `CexDefault.cexD_refutes`, `cexD_rejected` (`IngestUnfoldCexDefault`) | `simFrag` (`singleDefault`) |
| shim-named untabled locals | An untabled local declaration named like a runtime shim (e.g. `Nat.add`, 2 args) passes `calleeCoveredB` but `matchRuntimeShimFap?` lowers the call to the shim, not to the local. | `shimName_natAdd`, `shimName_local_covered` (`IngestSimCallLocalSim`); `CexShim.refutes`, `CexShim.s_progSimFrag_rejected` (`IngestUnfoldCexShim`) | `simFrag` (untabled ⇒ not a shim name) |
| untyped `cases` scrutinee / `box` / `Bool` ctors | `LCNFEval` is untyped (an `fvar` copy binds any value; `cases` dispatches on `valTag`), ingest lowers by declared type: an object copied into a `UInt8` makes the lowered `cases` stuck; a `Bool.false` `CtorInfo` with `cidx = 1` returns `1` in LCNF and `0` after ingest. Same for ill-typed entry arguments. | `Cex.cex_lcnf`, `cex_omni_stuck`, `cexBool_lcnf`, `cexBool_omni` (`IngestUnfoldCex`); `cex_untyped_typed_false`, `cex_bool_typed_false`, `cexDecl_untyped_rejected`, `cexDecl_bool_rejected` (`LCNFEvalWit`); `CexConf.cexA_refutes`, `cexA_inputs_rejected` (`IngestUnfoldCexConf`, `IngestUnfoldInputs`) | `declTyped` (`declInFragB`), `InputsConform` |
| world tokens (`lcVoid`) | Ingest erases a parameter whose type classifies to `unit` (e.g. `lcVoid Nat`, an `.app`) as a world token, but `LCNFEval` only treats `isVoidType` parameters as void: the argument lists disagree. Interim: no world-token binders/params at all (`notVoidTy`). | `worldCexParam_ingest_erases`, `worldCexParam_not_void`, `worldParamsVoid_counterexample`, `worldCexDecl_rejected` (`LCNFEvalWit`), `bindUnits_mutant` (`IngestSimPrimWorld`); `CexWorld.refutesParam` (a world parameter breaks the `bindParamList` conclusion), `CexWorld.refutesCall` + `callWorldMatch_fails` (`declCallsOK` admits a non-world argument at a world parameter; the checked `argsFitW` gives `CallWorldMatch`: `callWorldMatch_of_fitW`) (`IngestUnfoldCexWorld`) | `worldParamsVoid` (`declInFragB`); interim: `progSimFrag` (`notVoidTy`). A world-token variant of the theorem is planned (C4: `declCallsOK` moving to the stricter checked `argsFitW`). The witness uses no world tokens. |
| untabled external callees; junk decls with a callee's name | `OracleAgree` constrains only tabled callees; `find?` takes the first declaration with a mangled name. | `cexCall_refutes`, `cexB_refutes` (`IngestUnfoldCexCall`), `mangleInjective_dup_refuted` (`IngestUnfoldHyp`) | `CalleesCovered`, `hm : ingestDecls … = .ok progN.decls`, `MangleInjective` |
| ill-classed call sites | e.g. `let x : UInt8 := g y` with `g : Obj → Obj`. | `callCex_rejected`, `callBadArg_rejected`, `extCall_object_result_rejected` (`LCNFProgFrag`) | `declCallsOK` |
| `pap`, closures, `.fun`, floats | Not in `LCNFEval`'s fragment. | — | `InFragment` / `simFrag` |

## What remains trusted for Track C

- `LCNFEval` as a model of Lean's `.impure` LCNF (pinned to v4.36.0); the claim is about that model.
- The FFI and C runtime: `ExtResultsConform`, `OracleAgree`, `ShimAgree` (the C code behind externs and the
  `lean_native_rt_ctor_set*` shims). Floats and multithreaded RC are outside the fragment.
- The interim `progSimFrag` restrictions (world tokens, reset/reuse windows) are being lifted by C3/C4; each lift
  must come with the simulation lemma, not a weaker statement.
