import LeanNative.Proofs.RealLCNFBridge.StepCases
import LeanNative.Proofs.RealLCNFBridge.CtorScalarCall
import LeanNative.IR.RealLCNFCallSemantics
import LeanNative.Semantics.EvalCalls

/-!
# L2 helpers: environment-aware mirrors of the step-level L1 lemmas

Contract: `lean/LeanNative/Proofs/LowerCalls.lean` ("The helper lemmas landed as
expected"). `evalCodeF` and `evalStepF` mirror `evalCode`/`evalStep` clause for clause
with one new rule each, plus `evalStepF`'s two refusals: the `.jp` guard
(`hasJmpToPure`) and the `outsideCallFragment` gate ahead of the `.let` value dispatch
(string-literal and big-`Nat` lets, closure applies and `pap` error there, so the
soundness statements here say nothing about a run that reaches one). Every lemma here
mirrors its L1 original with the environment threaded through. What is parameterized is the resolved-call OBLIGATION and the induction
hypothesis (`lowerLetStep_soundF`'s `hcall` and the `ih` binders), NOT the evaluator
pair: each statement fixes `evalStepF Δ`/`evalCodeF Φ`, so a sibling rung re-instantiates
this file's SHAPE with its own evaluators (as L3's `CallsR.lean` does) rather than these
lemmas. `evalCodeF` is well-founded-recursive (lexicographic `(Φ.length, code)`)
and its `.letBind` arm holds a dependent matcher (`match hc : FuncEnv.callTarget? …`), so
the mirrors go through the plain-match unfolding equations below instead of `dsimp`.
-/

namespace LeanNative.Proofs

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.IR.RealLCNFCallSemantics
open LeanNative.Semantics

/-- `evalCodeF` on a `.letBind`, as a plain (non-dependent) match on
    `FuncEnv.callTarget?` — the dependent `hc` binder in the definition exists only for
    termination, so the two forms agree. -/
theorem evalCodeF_letBind (Φ : FuncEnv) (fuel : Nat) (env : VarEnv) (st : HeapState)
    (dst : VarId) (ty : LNIRType) (val : LNIRExpr) (k : LNIRCode) :
    evalCodeF Φ fuel env st (.letBind dst ty val k) =
      match FuncEnv.callTarget? Φ val with
      | some ((ld, fuelD), Φ', args) =>
        match evalVarList env args with
        | .ok vals =>
          if vals.length = ld.params.length then
            match evalCodeF Φ' fuelD
                ((ld.params.zip vals).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty)
                st ld.body with
            | .ok (v, st') => evalCodeF Φ fuel (env.bind dst v) st' k
            | .error err => .error err
          else .error (.typeError "call arity mismatch")
        | .error err => .error err
      | none =>
        match evalExpr env st val with
        | .ok (v, st') => evalCodeF Φ fuel (env.bind dst v) st' k
        | .error err => .error err := by
  -- `rw [eq_def]` unfolds ONLY the left-hand application (the right-hand occurrences
  -- carry different arguments, so the instantiated pattern leaves them alone; a bare
  -- `unfold` would rewrite them too and the fold-back pattern never matches).
  rw [evalCodeF.eq_def]
  try simp only []
  split <;> rename_i heq <;>
    simp only [heq] <;> try rfl

/-- The non-call instance of `evalCodeF_letBind`: with the environment lookup a miss the
    arm is `evalCode`'s byte for byte (modulo the recursive occurrence). -/
theorem evalCodeF_letBind_evalExpr {Φ : FuncEnv} {val : LNIRExpr}
    (hnc : FuncEnv.callTarget? Φ val = none)
    (fuel : Nat) (env : VarEnv) (st : HeapState) (dst : VarId) (ty : LNIRType)
    (k : LNIRCode) :
    evalCodeF Φ fuel env st (.letBind dst ty val k) =
      match evalExpr env st val with
      | .ok (v, st') => evalCodeF Φ fuel (env.bind dst v) st' k
      | .error err => .error err := by
  rw [evalCodeF_letBind, hnc]

/-- Mirror of `evalCode_fuel_mono_step` (contract-named helper): the LNIR fuel is
    pass-through except for loop bounds, and a resolved call runs the callee at ITS
    entry's fuel, which does not move with the ambient fuel. -/
theorem evalCodeF_fuel_mono_step (Φ : FuncEnv) (f : Nat) :
    ∀ (c : LNIRCode) (venv : VarEnv) (hst : HeapState) (v : Val) (hst' : HeapState),
    evalCodeF Φ f venv hst c = .ok (v, hst') → evalCodeF Φ (f + 1) venv hst c = .ok (v, hst')
  | .letBind dst ty val k, venv, hst, v, hst', h => by
    rw [evalCodeF_letBind] at h ⊢
    cases hcc : FuncEnv.callTarget? Φ val with
    | none =>
      -- `cases hcc` substituted the discriminant in the goal already; reduce the
      -- resulting ground matchers on both sides.
      rw [hcc] at h
      simp only at h ⊢
      cases he : evalExpr venv hst val with
      | error _ => rw [he] at h; exact nomatch h
      | ok p =>
        rw [he] at h
        exact evalCodeF_fuel_mono_step Φ f k (venv.bind dst p.1) p.2 v hst' h
    | some pt =>
      rcases pt with ⟨⟨ld, fuelD⟩, Φ', args⟩
      rw [hcc] at h
      simp only at h ⊢
      cases hvl : evalVarList venv args with
      | error _ => rw [hvl] at h; exact nomatch h
      | ok vals =>
        rw [hvl] at h
        simp only at h ⊢
        by_cases hlen : vals.length = ld.params.length
        · rw [ite_eq_left hlen] at h ⊢
          cases hcal : evalCodeF Φ' fuelD
              ((ld.params.zip vals).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty)
              hst ld.body with
          | error _ => rw [hcal] at h; exact nomatch h
          | ok pr =>
            rw [hcal] at h
            exact evalCodeF_fuel_mono_step Φ f k (venv.bind dst pr.1) pr.2 v hst' h
        · rw [ite_eq_right hlen] at h; exact nomatch h
  | .rawStore pv iv vv elemTy k, venv, hst, v, hst', h => by
    unfold evalCodeF at h ⊢
    cases hp : venv pv <;> cases hi : venv iv <;>
      cases hv : venv vv <;> simp only [hp, hi, hv] at h <;> try contradiction
    rename_i vp vi vv0
    cases vp <;> cases vi <;>
      cases vv0 <;> simp only at h ⊢ <;> try contradiction
    all_goals (
      rename_i bufId idx val
      cases hw : hst.writeElemExclusive bufId idx.toNat (maskElemVal elemTy val) <;> simp only [hw] at h ⊢
      · contradiction
      · rename_i hst1; exact evalCodeF_fuel_mono_step Φ f k venv hst1 v hst' h)
  | .incRef ov cnt k, venv, hst, v, hst', h => by
    unfold evalCodeF at h ⊢
    cases he : hst.evalIncRef venv ov cnt with
    | error _ => rw [he] at h; exact nomatch h
    | ok hst1 => rw [he] at h; exact evalCodeF_fuel_mono_step Φ f k venv hst1 v hst' h
  | .decRef ov cnt k, venv, hst, v, hst', h => by
    unfold evalCodeF at h ⊢
    cases he : hst.evalDecRef venv ov cnt with
    | error _ => rw [he] at h; exact nomatch h
    | ok hst1 => rw [he] at h; exact evalCodeF_fuel_mono_step Φ f k venv hst1 v hst' h
  | .ite cv t e, venv, hst, v, hst', h => by
    unfold evalCodeF at h ⊢
    cases hc : venv cv <;> rw [hc] at h
    · exact nomatch h
    · rename_i vc; cases vc with
      | bool b => cases b <;> exact evalCodeF_fuel_mono_step Φ f _ venv hst v hst' h
      | u64 n => by_cases hn : n != 0 <;> simp only [hn, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
          exact evalCodeF_fuel_mono_step Φ f _ venv hst v hst' h
      | u256 w => by_cases hw : w != UInt256.zero <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
          exact evalCodeF_fuel_mono_step Φ f _ venv hst v hst' h
      | _ => exact nomatch h
  | .seqFor idxVar loVar hiVar accVar accInit _ stepBody k, venv, hst, v, hst', h => by
    unfold evalCodeF at h ⊢
    cases hlo : venv loVar <;> cases hhi : venv hiVar <;>
      cases hain : venv accInit <;> simp only [hlo, hhi, hain] at h <;> try contradiction
    rename_i vlo vhi initVal
    cases vlo <;> cases vhi <;>
      simp only at h ⊢ <;> try contradiction
    rename_i lo hi
    have hloop : ∀ cnt cur acc env0 st0 r,
        evalSeqLoop cnt cur idxVar accVar acc env0 st0 (fun se ss => evalCodeF Φ f se ss stepBody) = .ok r →
        evalSeqLoop cnt cur idxVar accVar acc env0 st0 (fun se ss => evalCodeF Φ (f + 1) se ss stepBody) = .ok r := by
      intro cnt; induction cnt with
      | zero => intro _ _ _ _ _ hr; exact hr
      | succ cnt' ihc =>
        intro cur acc env0 st0 r hr; dsimp only [evalSeqLoop] at hr ⊢
        cases hs : evalCodeF Φ f ((env0.bind idxVar (.u64 cur.toUInt64)).bind accVar acc) st0 stepBody with
        | error _ => rw [hs] at hr; exact nomatch hr
        | ok pr =>
          rw [hs] at hr
          rw [evalCodeF_fuel_mono_step Φ f stepBody _ st0 pr.1 pr.2 hs]
          exact ihc (cur + 1) pr.1 env0 pr.2 r hr
    cases hl : evalSeqLoop (hi.toNat - lo.toNat) lo.toNat idxVar accVar initVal venv hst
        (fun se ss => evalCodeF Φ f se ss stepBody) with
    | error _ => rw [hl] at h; exact nomatch h
    | ok pr =>
      rw [hl] at h; rw [hloop _ _ _ _ _ pr hl]
      exact evalCodeF_fuel_mono_step Φ f k (venv.bind accVar pr.1) pr.2 v hst' h
  | .parFor outVar lenVar inputs elemTy kernel k, venv, hst, v, hst', h => by
    unfold evalCodeF at h ⊢
    have hpf : ∀ r, evalParFor f venv hst lenVar inputs kernel elemTy = .ok r →
        evalParFor (f + 1) venv hst lenVar inputs kernel elemTy = .ok r := by
      intro r hp; unfold evalParFor at hp ⊢
      cases hl : venv lenVar <;> rw [hl] at hp
      · exact nomatch hp
      · rename_i vl
        cases vl with
        | u64 n =>
          dsimp only at hp ⊢
          by_cases hgt : n.toNat > f
          · simp only [hgt, ↓reduceIte] at hp; exact nomatch hp
          · have hgt' : ¬(n.toNat > f + 1) := by omega
            simp only [hgt, hgt', ↓reduceIte] at hp ⊢; exact hp
        | _ => exact nomatch hp
    cases hp : evalParFor f venv hst lenVar inputs kernel elemTy with
    | error _ => rw [hp] at h; exact nomatch h
    | ok pr =>
      rw [hp] at h; rw [hpf pr hp]
      exact evalCodeF_fuel_mono_step Φ f k (venv.bind outVar pr.1) pr.2 v hst' h
  | .ret x, venv, hst, v, hst', h => by
    unfold evalCodeF at h ⊢; exact h
  | .unreachable, venv, hst, v, hst', h => by
    unfold evalCodeF at h ⊢; exact h

/-- Reserved runtime symbols: `builtinCallNames` BY DEFINITION in one direction
    (reserved IS that list). That every name `evalExpr` interprets is in
    `builtinCallNames` holds because `FuncEnv.callTarget?_of_evalExpr_ok`'s name chain
    would stop compiling otherwise; nothing here checks the reverse inclusion. A lowered
    local callee must not shadow them (clause of `DeclEnvLowers`
    in `Proofs/LowerCalls.lean`, which uses THIS definition) — not to protect intrinsic
    calls, which the intrinsic filter inside `callTarget?` already refuses under every
    environment (`FuncEnv.callTarget?_builtin` below), but so no lowered callee's OWN
    calls are swallowed by that filter and handed to `evalExpr` as an intrinsic. Every
    name OUTSIDE the interpreted set is admissible: an earlier prefix form (`startsWith
    "lean_native_"`) reserved names no intrinsic ever uses, and a mangled local callee
    under that prefix would have made `DeclEnvLowers` unprovable for its whole
    environment — the theorems silently empty for its callers. -/
def reservedRuntimeName (s : String) : Bool :=
  builtinCallNames.contains s

/-- A `FuncEnv.lookup?` hit names an entry of the environment: the returned pair is a
    member of `Φ` and its declaration carries the looked-up symbol as its name. -/
theorem FuncEnv.lookup?_mem :
    ∀ (Φ : FuncEnv) (fn : String) (p : LNIRDecl × Nat) (Φ' : FuncEnv),
      LeanNative.Semantics.FuncEnv.lookup? Φ fn = some (p, Φ') → p ∈ Φ ∧ p.1.name = fn
  | [], _, _, _, h => nomatch h
  | p0 :: Φ, fn, p, Φ', h => by
    unfold LeanNative.Semantics.FuncEnv.lookup? at h
    cases hbe : (p0.1.name == fn) with
    | true =>
      simp only [hbe, ↓reduceIte] at h
      injection h with h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨.head _, eq_of_beq hbe⟩
    | false =>
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
      rcases FuncEnv.lookup?_mem Φ fn p Φ' h with ⟨hm, hn⟩
      exact ⟨.tail _ hm, hn⟩

/-- Every runtime intrinsic `evalExpr` interprets (`builtinCallNames`) carries a reserved
    runtime name — definitionally, since the reserved set IS the interpreted set — so a
    symbol `DeclEnvLowers` admits (unreserved) is never a builtin and the intrinsic
    filter inside `FuncEnv.callTarget?` passes it through. -/
theorem reservedRuntimeName_of_builtin {s : String}
    (h : builtinCallNames.contains s = true) : reservedRuntimeName s = true := h

/-- A call to a runtime intrinsic resolves against NO function environment: the intrinsic
    filter inside `FuncEnv.callTarget?` sits AFTER the lookup, so a `builtinCallNames`
    name returns `none` under every `Φ`, with no condition on the environment's names —
    the fact the dispatch rests on is that `evalExpr` interprets an intrinsic before any
    call table is consulted, and the filter encodes exactly that. -/
theorem FuncEnv.callTarget?_builtin {fn : String}
    (hb : builtinCallNames.contains fn = true) (Φ : FuncEnv)
    (args : List VarId) (ty : LNIRType) :
    LeanNative.Semantics.FuncEnv.callTarget? Φ (.call fn args ty false) = none := by
  unfold LeanNative.Semantics.FuncEnv.callTarget?
  simp only []
  cases hlk : LeanNative.Semantics.FuncEnv.lookup? Φ fn with
  | none => rfl
  | some p =>
    obtain ⟨pd, Φ'⟩ := p
    show (if builtinCallNames.contains fn = true then none else some (pd, Φ', args)) = none
    exact if_pos hb

/-- The case-split environment of a `cases` alternative keeps the (empty) legacy call
    table: the pointwise-`none` mirror of `funcsRel_envIn`, consumed where the L2 step
    statements thread the emptiness hypothesis through an alternative's environment. -/
theorem envIn_funcs_none {lenv : LEnv} (hfuncs : ∀ f, lenv.funcs f = none)
    (discr? : Option Lean.FVarId) (cname : Lean.Name) :
    ∀ f : Lean.Name, ((match discr? with
      | some dx => if (lenv.vals dx).isSome then lenv.withCtor dx cname else lenv
      | none => lenv) : LEnv).funcs f = none := by
  intro f
  cases discr? with
  | none => exact hfuncs f
  | some dx =>
    show (if (lenv.vals dx).isSome then lenv.withCtor dx cname else lenv).funcs f = none
    split <;> exact hfuncs f

/-- H3.2-C12-SHARED: the failed-`.ctorAlt` environment keeps the (empty) legacy call
    table: the pointwise-`none` mirror of `funcsRel_ctorAltNo`. -/
theorem ctorAltNo_funcs_none {lenv : LEnv} (hfuncs : ∀ f, lenv.funcs f = none)
    (discr? : Option Lean.FVarId) (cname : Lean.Name) :
    ∀ f : Lean.Name, (lenv.ctorAltNo discr? cname).funcs f = none := by
  intro f
  cases discr? with
  | none => exact hfuncs f
  | some dx => dsimp only [LEnv.ctorAltNo]; split <;> exact hfuncs f

/-- H3.2-C12-SHARED: the catch-all `.default` environment keeps the (empty) legacy call
    table: the pointwise-`none` mirror of `funcsRel_defaultEnv`. -/
theorem defaultEnv_funcs_none {lenv : LEnv} (hfuncs : ∀ f, lenv.funcs f = none)
    (ctx : RealBridgeCtx) (discr? : Option Lean.FVarId) :
    ∀ f : Lean.Name, (lenv.defaultEnv ctx discr?).funcs f = none := by
  intro f
  cases discr? with
  | none => exact hfuncs f
  | some dx =>
    dsimp only [LEnv.defaultEnv]
    split
    · split <;> exact hfuncs f
    · exact hfuncs f

/-- Every `.call` that `evalExpr` interprets successfully names a runtime intrinsic
    (read off its name chain: extern calls and unknown names error), so the call resolves
    to no entry of ANY function environment — the intrinsic filter inside `callTarget?`
    returns `none` for builtins whatever `Φ` holds, and the `Φ`-first dispatch in
    `evalCodeF` never captures an expression the old evaluator succeeds on. This is the
    abstract-`rhs` fact the non-call let mirror consumes. -/
theorem FuncEnv.callTarget?_of_evalExpr_ok {Φ : FuncEnv}
    {env : VarEnv} {st : HeapState} {e : LNIRExpr} {pr : Val × HeapState}
    (hok : evalExpr env st e = .ok pr) :
    LeanNative.Semantics.FuncEnv.callTarget? Φ e = none := by
  have hcb : ∀ {s L : String}, (s == L) = true → builtinCallNames.contains L = true →
      builtinCallNames.contains s = true := fun hbe hL => by rw [eq_of_beq hbe]; exact hL
  cases e <;> try rfl
  case call fn args ty ext =>
    cases ext
    · dsimp only [evalExpr] at hok
      cases hvl : evalVarList env args <;> rw [hvl] at hok
      · exact nomatch hok
      · simp only [Bool.false_eq_true, ↓reduceIte] at hok
        cases hc1 : (fn == "lean_native_box_u64" || fn == "lean_native_unbox_u64")
        · rw [hc1] at hok
          simp only [Bool.false_eq_true, ↓reduceIte] at hok
          cases hc2 : (fn == "lean_native_ensure_exclusive")
          · rw [hc2] at hok
            simp only [Bool.false_eq_true, ↓reduceIte] at hok
            cases hc3 : (fn == "lean_native_sarray_len")
            · rw [hc3] at hok
              simp only [Bool.false_eq_true, ↓reduceIte] at hok
              cases hc4 : (fn == "lean_mark_mt")
              · rw [hc4] at hok
                simp only [Bool.false_eq_true, ↓reduceIte] at hok
                cases hc5 : (fn == "lean_native_ctor_set" || fn == "lean_native_ctor_set_scalar")
                · rw [hc5] at hok
                  simp only [Bool.false_eq_true, ↓reduceIte] at hok
                  cases hc6 : (fn == "lean_native_ctor_set_tag")
                  · rw [hc6] at hok
                    simp only [Bool.false_eq_true, ↓reduceIte] at hok
                    cases hc7 : (fn == "lean_native_del_obj")
                    · rw [hc7] at hok
                      simp only [Bool.false_eq_true, ↓reduceIte] at hok
                      cases hc8 : (fn == "lean_native_ctor_tag")
                      · rw [hc8] at hok
                        simp only [Bool.false_eq_true, ↓reduceIte] at hok
                        cases hc9 : (fn == "lean_native_dec_box")
                        · rw [hc9] at hok
                          simp only [Bool.false_eq_true, ↓reduceIte] at hok
                          exact nomatch hok
                        · exact FuncEnv.callTarget?_builtin (hcb hc9 (by decide)) Φ args ty
                      · exact FuncEnv.callTarget?_builtin (hcb hc8 (by decide)) Φ args ty
                    · exact FuncEnv.callTarget?_builtin (hcb hc7 (by decide)) Φ args ty
                  · exact FuncEnv.callTarget?_builtin (hcb hc6 (by decide)) Φ args ty
                · rcases (Bool.or_eq_true _ _).mp hc5 with hbe | hbe <;>
                    exact FuncEnv.callTarget?_builtin (hcb hbe (by decide)) Φ args ty
              · exact FuncEnv.callTarget?_builtin (hcb hc4 (by decide)) Φ args ty
            · exact FuncEnv.callTarget?_builtin (hcb hc3 (by decide)) Φ args ty
          · exact FuncEnv.callTarget?_builtin (hcb hc2 (by decide)) Φ args ty
        · rcases (Bool.or_eq_true _ _).mp hc1 with hbe | hbe <;>
            exact FuncEnv.callTarget?_builtin (hcb hbe (by decide)) Φ args ty
    · rfl

/-- Mirror of `escapeBoxOnePure_rel` at a fixed `Φ`: `wrapEscapeBoxPure` wraps `.boxScalar`
    (not a `.call`), so `evalCodeF` peels it via `evalCodeF_letBind_evalExpr rfl`. -/
theorem escapeBoxOnePure_relF (Φ : FuncEnv) (ctx : RealBridgeCtx) (st st1 : RealBridgeState)
    (lenv : LEnv) (venv : VarEnv) (fuel : Nat) (hst : HeapState)
    (v v' : VarId) (b? : Option (VarId × VarId × LNIRType)) (val : Val)
    (hinv : BridgeStateInv st lenv venv)
    (hvLt : v < st.nextVarId) (hvVal : venv v = some val)
    (h : escapeBoxOnePure ctx st v = .ok (v', b?, st1)) :
    ∃ venv1,
      BridgeStateInv st1 lenv venv1 ∧
      (∀ u, u < st.nextVarId → venv1 u = venv u) ∧
      v' < st1.nextVarId ∧
      venv1 v' = some val ∧
      (∀ b src bty, b? = some (b, src, bty) → b = v' ∧ src = v ∧ st.getRawImm? v = some bty) ∧
      ∀ body,
        evalCodeF Φ (fuel + 1) venv hst
          (wrapEscapeBoxPure (match b? with | some b => [b] | none => []) body) =
        evalCodeF Φ (fuel + 1) venv1 hst body := by
  unfold escapeBoxOnePure at h
  cases hri : st.getRawImm? v with
  | none =>
    rw [hri] at h; injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
    exact ⟨venv, hinv, fun _ _ => rfl, hvLt, hvVal, (fun _ _ _ hc => nomatch hc), fun _ => rfl⟩
  | some bty =>
    rw [hri] at h; dsimp only at h
    cases hcls : boxScalarClassOk ctx.arch bty <;> simp only [hcls, ↓reduceIte, Bool.false_eq_true] at h
    · exact nomatch h
    · injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      rcases freshVar_spec st .objPtr with ⟨hb1, hbNext, -⟩
      refine ⟨venv.bind (st.freshVar .objPtr).1 val,
        bridgeInv_freshVar st lenv venv .objPtr val hinv,
        fun u hu => by rw [hb1]; exact venv_bind_fresh venv _ u hu val,
        by rw [hb1, hbNext]; exact Nat.lt_succ_self _,
        VarEnv.bind_self _ _ _,
        fun b src bty' hc => by
          injection hc with h1; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl⟩,
        fun body => ?_⟩
      dsimp only [wrapEscapeBoxPure]
      rw [evalCodeF_letBind_evalExpr rfl]
      dsimp only [evalExpr]
      rw [hvVal]

/-- Mirror of `wrapEscapeBox_sound` at a fixed `Φ`. -/
theorem wrapEscapeBox_soundF (Φ : FuncEnv) (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) :
    ∀ (vs : List VarId) (st st1 : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
      (vs' : List VarId) (bs : List (VarId × VarId × LNIRType)) (vals : List Val),
      BridgeStateInv st lenv venv →
      (∀ u ∈ vs, u < st.nextVarId) →
      evalVarList venv vs = .ok vals →
      escapeBoxListPure ctx st vs = .ok (vs', bs, st1) →
      ∃ venv1,
        BridgeStateInv st1 lenv venv1 ∧
        (∀ u, u < st.nextVarId → venv1 u = venv u) ∧
        (∀ u ∈ vs', u < st1.nextVarId) ∧
        evalVarList venv1 vs' = .ok vals ∧
        ∀ body, evalCodeF Φ (fuel + 1) venv hst (wrapEscapeBoxPure bs body) = evalCodeF Φ (fuel + 1) venv1 hst body
  | [], st, st1, _, venv, _, _, vals, hinv, _, hvl, h => by
    injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
    injection hvl with hveq; subst hveq
    exact ⟨venv, hinv, fun _ _ => rfl, (fun _ hm => nomatch hm), rfl, fun _ => rfl⟩
  | v :: rest, st, st1, lenv, venv, _, _, vals, hinv, hlt, hvl, h => by
    unfold escapeBoxListPure at h; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    dsimp only [evalVarList] at hvl
    cases hv : venv v with
    | none => rw [hv] at hvl; exact nomatch hvl
    | some val0 =>
      rw [hv] at hvl
      cases hvr : evalVarList venv rest with
      | error _ => rw [hvr] at hvl; exact nomatch hvl
      | ok valsR =>
        rw [hvr] at hvl; injection hvl with hveq; subst hveq
        cases h1 : escapeBoxOnePure ctx st v with
        | error _ => rw [h1] at h; exact nomatch h
        | ok p1 =>
          rw [h1] at h; rcases p1 with ⟨v', b?, stA⟩; dsimp only at h
          have hvLt : v < st.nextVarId := hlt v (.head _)
          rcases escapeBoxOnePure_relF Φ ctx st stA lenv venv fuel hst v v' b? val0 hinv hvLt hv h1 with
            ⟨venvA, hinvA, hagreeA, hv'Lt, hv'Val, _, hwrap1⟩
          have hmonoA := escapeBoxOnePure_mono ctx st stA v v' b? h1
          have hltRestA : ∀ u ∈ rest, u < stA.nextVarId :=
            fun u hu => Nat.lt_of_lt_of_le (hlt u (.tail _ hu)) hmonoA.1
          have hvrA : evalVarList venvA rest = .ok valsR := by
            have heq := evalVarList_venv_agree rest venv venvA st.nextVarId (fun u hu => hlt u (.tail _ hu)) hagreeA
            rw [heq, hvr]
          cases h2 : escapeBoxListPure ctx stA rest with
          | error _ => rw [h2] at h; exact nomatch h
          | ok p2 =>
            rw [h2] at h; rcases p2 with ⟨rest', bsR, stB⟩
            injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
            rcases wrapEscapeBox_soundF Φ ctx fuel hst rest stA stB lenv venvA rest' bsR valsR hinvA hltRestA hvrA h2 with
              ⟨venvB, hinvB, hagreeB, hltRest', hvlRest', hwrapR⟩
            have hmonoB := escapeBoxListPure_mono ctx rest stA stB rest' bsR h2
            refine ⟨venvB, hinvB,
              fun u hu => (hagreeB u (Nat.lt_of_lt_of_le hu hmonoA.1)).trans (hagreeA u hu),
              fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hu
                · exact Nat.lt_of_lt_of_le hv'Lt hmonoB.1
                · exact hltRest' u hu,
              ?_, fun body => ?_⟩
            · dsimp only [evalVarList]
              rw [(hagreeB v' hv'Lt).trans hv'Val, hvlRest']
            · cases b? with
              | none => exact (hwrap1 _).trans (hwrapR body)
              | some b =>
                change evalCodeF Φ (fuel + 1) venv hst (wrapEscapeBoxPure [b] (wrapEscapeBoxPure bsR body)) = _
                exact (hwrap1 _).trans (hwrapR body)

/-- Mirror of `escapeBoxCallArgsPure_rel` at a fixed `Φ` (for `LowerCalls`). -/
theorem escapeBoxCallArgsPure_relF (Φ : FuncEnv) (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) :
    ∀ (vs : List VarId) (abi : List (Bool × Bool)) (st st1 : RealBridgeState) (lenv : LEnv)
      (venv : VarEnv) (vs' : List VarId) (bs : List (VarId × VarId × LNIRType))
      (decs : List (VarId × VarId)) (vals : List Val),
      BridgeStateInv st lenv venv →
      (∀ u ∈ vs, u < st.nextVarId) →
      evalVarList venv vs = .ok vals →
      escapeBoxCallArgsPure ctx st vs abi = .ok (vs', bs, decs, st1) →
      ∃ venv1,
        BridgeStateInv st1 lenv venv1 ∧
        st1.fvarMap = st.fvarMap ∧
        (∀ u, u < st.nextVarId → venv1 u = venv u) ∧
        (∀ u ∈ vs', u < st1.nextVarId) ∧
        evalVarList venv1 vs' = .ok vals ∧
        (∀ d ∈ decs, st.nextVarId ≤ d.2 ∧ d.2 < d.1 ∧ d.1 < st1.nextVarId ∧ (venv1 d.2).isSome = true) ∧
        (∀ d ∈ decs, ∀ d' ∈ decs, d.1 ≠ d'.2) ∧
        ∀ body, evalCodeF Φ (fuel + 1) venv hst (wrapEscapeBoxPure bs body) = evalCodeF Φ (fuel + 1) venv1 hst body
  | [], [], st, st1, _, venv, _, _, _, vals, hinv, _, hvl, h => by
    injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
    rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
    injection hvl with hveq; subst hveq
    exact ⟨venv, hinv, rfl, fun _ _ => rfl, (fun _ hm => nomatch hm), rfl,
      (fun _ hm => nomatch hm), (fun _ hm => nomatch hm), fun _ => rfl⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | v :: rest, (isPtr, isBor) :: abiRest, st, st1, lenv, venv, _, _, _, vals, hinv, hlt, hvl, h => by
    unfold escapeBoxCallArgsPure at h; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    dsimp only [evalVarList] at hvl
    cases hv : venv v with
    | none => rw [hv] at hvl; exact nomatch hvl
    | some val0 =>
      rw [hv] at hvl
      cases hvr : evalVarList venv rest with
      | error _ => rw [hvr] at hvl; exact nomatch hvl
      | ok valRest =>
        rw [hvr] at hvl; injection hvl with hveq; subst hveq
        cases isPtr with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hr : escapeBoxCallArgsPure ctx st rest abiRest with
          | error _ => rw [hr] at h; exact nomatch h
          | ok pr =>
            rw [hr] at h; rcases pr with ⟨vsR, bsR, decsR, st2⟩; dsimp only at h
            injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
            rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
            have hmR := escapeBoxCallArgsPure_mono ctx rest abiRest st st2 vsR bsR decsR hr
            rcases escapeBoxCallArgsPure_relF Φ ctx fuel hst rest abiRest st st2 lenv venv
                vsR bsR decsR valRest hinv (fun u hu => hlt u (.tail _ hu)) hvr hr with
              ⟨venv2, hinv2, hfm2, hagree2, hlt2, hvl2, hdecs2, hdisj2, hwrap2⟩
            refine ⟨venv2, hinv2, hfm2, hagree2, fun u hu => ?_, ?_, hdecs2, hdisj2, hwrap2⟩
            · rcases List.mem_cons.mp hu with rfl | hu
              · exact Nat.lt_of_lt_of_le (hlt u (.head _)) hmR.1
              · exact hlt2 u hu
            · dsimp only [evalVarList]; rw [hagree2 v (hlt v (.head _)), hv, hvl2]
        | true =>
          simp only [↓reduceIte] at h
          cases h1 : escapeBoxOnePure ctx st v with
          | error _ => rw [h1] at h; exact nomatch h
          | ok p1 =>
            rw [h1] at h; rcases p1 with ⟨v', b?, stM⟩; dsimp only at h
            have hfmM : stM.fvarMap = st.fvarMap := by
              unfold escapeBoxOnePure at h1
              cases hri : st.getRawImm? v with
              | none =>
                rw [hri] at h1; injection h1 with hp1; rcases Prod.mk.inj hp1 with ⟨_, hp12⟩
                rcases Prod.mk.inj hp12 with ⟨_, hstEq⟩; rw [← hstEq]
              | some bty =>
                rw [hri] at h1; dsimp only at h1
                cases hcls : boxScalarClassOk ctx.arch bty <;> simp only [hcls, ↓reduceIte, Bool.false_eq_true] at h1
                · exact nomatch h1
                · injection h1 with hp1; rcases Prod.mk.inj hp1 with ⟨_, hp12⟩
                  rcases Prod.mk.inj hp12 with ⟨_, hstEq⟩; rw [← hstEq]; rfl
            have hbGe : ∀ b0 src0 bty0, b? = some (b0, src0, bty0) → st.nextVarId ≤ b0 := by
              intro b0 src0 bty0 hbEq
              unfold escapeBoxOnePure at h1
              cases hri : st.getRawImm? v with
              | none =>
                rw [hri] at h1; injection h1 with hp1; rcases Prod.mk.inj hp1 with ⟨_, hp12⟩
                rcases Prod.mk.inj hp12 with ⟨hbN, _⟩; rw [hbEq] at hbN; exact nomatch hbN
              | some bty =>
                rw [hri] at h1; dsimp only at h1
                cases hcls : boxScalarClassOk ctx.arch bty <;> simp only [hcls, ↓reduceIte, Bool.false_eq_true] at h1
                · exact nomatch h1
                · injection h1 with hp1; rcases Prod.mk.inj hp1 with ⟨_, hp12⟩
                  rcases Prod.mk.inj hp12 with ⟨hbS, _⟩; rw [hbEq] at hbS
                  injection hbS with hbT; rcases Prod.mk.inj hbT with ⟨rfl, _⟩
                  exact Nat.le_refl _
            cases hr : escapeBoxCallArgsPure ctx (allocBorrowedBoxDec isBor stM b?).2 rest abiRest with
            | error _ => rw [hr] at h; exact nomatch h
            | ok pr =>
              rw [hr] at h; rcases pr with ⟨vsR, bsR, decsR, st2⟩; dsimp only at h
              injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
              rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
              have hm1 := escapeBoxOnePure_mono ctx st stM v v' b? h1
              have hmd : StMono stM (allocBorrowedBoxDec isBor stM b?).2 ∧
                  (allocBorrowedBoxDec isBor stM b?).2.fvarMap = stM.fvarMap ∧
                  (∀ tmp b, (allocBorrowedBoxDec isBor stM b?).1 = some (tmp, b) →
                    st.nextVarId ≤ b ∧ b < tmp ∧ tmp = stM.nextVarId ∧
                    (allocBorrowedBoxDec isBor stM b?).2.nextVarId = stM.nextVarId + 1 ∧ b = v') := by
                unfold allocBorrowedBoxDec
                cases hb? : b? with
                | none =>
                  exact ⟨⟨Nat.le_refl _, fun _ _ => rfl⟩, rfl, fun _ _ h0 => nomatch h0⟩
                | some t =>
                  rcases t with ⟨b0, src0, bty0⟩
                  cases hcond : (isBor && isHeapBoxScalarTy bty0) with
                  | false =>
                    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨⟨Nat.le_refl _, fun _ _ => rfl⟩, trivial, fun _ _ h0 => by cases h0⟩
                  | true =>
                    simp only [hcond, ↓reduceIte]
                    rcases freshVar_spec stM .unit with ⟨h1v, hN, hT, _, _, _⟩
                    rcases escapeBoxOnePure_relF Φ ctx st stM lenv venv fuel hst v v' (some (b0, src0, bty0)) val0 hinv
                        (hlt v (.head _)) hv (hb? ▸ h1) with ⟨_, _, _, hv'Lt, _, hbSpec, _⟩
                    rcases hbSpec b0 src0 bty0 rfl with ⟨rfl, _, _⟩
                    refine ⟨⟨by rw [hN]; exact Nat.le_succ _,
                      fun u hu => by rw [hT u, nat_beq_false (Nat.ne_of_lt hu)]; rfl⟩, rfl, ?_⟩
                    intro tmp b h0; injection h0 with hp0; rcases Prod.mk.inj hp0 with ⟨rfl, rfl⟩
                    exact ⟨hbGe b0 src0 bty0 hb?, by rw [h1v]; exact hv'Lt, h1v, hN, rfl⟩
              have hm2 := escapeBoxCallArgsPure_mono ctx rest abiRest (allocBorrowedBoxDec isBor stM b?).2 st2 vsR bsR decsR hr
              rcases escapeBoxOnePure_relF Φ ctx st stM lenv venv fuel hst v v' b? val0 hinv
                  (hlt v (.head _)) hv h1 with ⟨venvM, hinvM, hagreeM, hv'Lt, hv'Val, _, hwrap1⟩
              have hinvD : BridgeStateInv (allocBorrowedBoxDec isBor stM b?).2 lenv venvM := by
                unfold allocBorrowedBoxDec
                cases hb? : b? with
                | none => exact hinvM
                | some t =>
                  rcases t with ⟨b0, src0, bty0⟩
                  cases hcond : (isBor && isHeapBoxScalarTy bty0) with
                  | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hinvM
                  | true =>
                    simp only [hcond, ↓reduceIte]
                    rcases freshVar_spec stM .unit with ⟨_, hN, hT, _, hCt, _⟩
                    exact bridgeInv_ext stM (stM.freshVar .unit).2 lenv venvM hinvM
                      (by rw [hN]; exact Nat.le_succ _)
                      (fun u hu => by rw [hT u, nat_beq_false (Nat.ne_of_lt hu)]; rfl) rfl (fun u _ => hCt u) rfl
              have hltRestD : ∀ u ∈ rest, u < (allocBorrowedBoxDec isBor stM b?).2.nextVarId :=
                fun u hu => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hlt u (.tail _ hu)) hm1.1) hmd.1.1
              have hvrM : evalVarList venvM rest = .ok valRest := by
                rw [evalVarList_venv_agree rest venv venvM st.nextVarId (fun u hu => hlt u (.tail _ hu)) hagreeM, hvr]
              rcases escapeBoxCallArgsPure_relF Φ ctx fuel hst rest abiRest (allocBorrowedBoxDec isBor stM b?).2 st2 lenv venvM
                  vsR bsR decsR valRest hinvD hltRestD hvrM hr with
                ⟨venv2, hinv2, hfm2, hagree2, hlt2, hvl2, hdecs2, hdisj2, hwrap2⟩
              have hliftRest : ∀ d, d ∈ decsR →
                  st.nextVarId ≤ d.2 ∧ d.2 < d.1 ∧ d.1 < st2.nextVarId ∧ (venv2 d.2).isSome = true := by
                intro d hd
                rcases hdecs2 d hd with ⟨hbGeD, hbLtT, htLt2, hbv⟩
                exact ⟨Nat.le_trans (Nat.le_trans hm1.1 hmd.1.1) hbGeD, hbLtT, htLt2, hbv⟩
              have hv'LtD : v' < (allocBorrowedBoxDec isBor stM b?).2.nextVarId := Nat.lt_of_lt_of_le hv'Lt hmd.1.1
              refine ⟨venv2, hinv2, (hfm2.trans hmd.2.1).trans hfmM,
                fun u hu => (hagree2 u (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hu hm1.1) hmd.1.1)).trans (hagreeM u hu),
                fun u hu => ?_, ?_, ?_, ?_, fun body => ?_⟩
              · rcases List.mem_cons.mp hu with rfl | hu
                · exact Nat.lt_of_lt_of_le hv'LtD hm2.1
                · exact hlt2 u hu
              · dsimp only [evalVarList]; rw [hagree2 v' hv'LtD, hv'Val, hvl2]
              · intro d hd
                cases hdp : (allocBorrowedBoxDec isBor stM b?).1 with
                | none =>
                  have hd' : d ∈ decsR := by simpa [hdp] using hd
                  exact hliftRest d hd'
                | some dp =>
                  rcases dp with ⟨tmp0, b0⟩
                  have hd' : d = (tmp0, b0) ∨ d ∈ decsR := by simpa [hdp] using hd
                  rcases hd' with rfl | hdR
                  · rcases hmd.2.2 tmp0 b0 hdp with ⟨hbGe0, hbLtT0, htmpEq, hdNext, rfl⟩
                    refine ⟨hbGe0, hbLtT0, ?_, ?_⟩
                    · exact Nat.lt_of_lt_of_le (by rw [htmpEq, hdNext]; exact Nat.lt_succ_self _) hm2.1
                    · rw [hagree2 b0 hv'LtD, hv'Val]; rfl
                  · exact hliftRest d hdR
              · intro d hd d' hd'
                cases hdp : (allocBorrowedBoxDec isBor stM b?).1 with
                | none =>
                  exact hdisj2 d (by simpa [hdp] using hd) d' (by simpa [hdp] using hd')
                | some dp =>
                  rcases dp with ⟨tmp0, b0⟩
                  rcases hmd.2.2 tmp0 b0 hdp with ⟨_, hbLtT0, htmpEq, hdNext, _⟩
                  have hdM : d = (tmp0, b0) ∨ d ∈ decsR := by simpa [hdp] using hd
                  have hd'M : d' = (tmp0, b0) ∨ d' ∈ decsR := by simpa [hdp] using hd'
                  rcases hdM with rfl | hdR <;> rcases hd'M with rfl | hd'R
                  · exact Nat.ne_of_gt hbLtT0
                  · have hge := (hdecs2 d' hd'R).1
                    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by rw [htmpEq, hdNext]; exact Nat.lt_succ_self _) hge)
                  · have hge := (hdecs2 d hdR).1
                    have hlt := (hdecs2 d hdR).2.1
                    have hbLtD : b0 < (allocBorrowedBoxDec isBor stM b?).2.nextVarId :=
                      Nat.lt_trans hbLtT0 (by rw [htmpEq, hdNext]; exact Nat.lt_succ_self _)
                    exact Nat.ne_of_gt (Nat.lt_trans (Nat.lt_of_lt_of_le hbLtD hge) hlt)
                  · exact hdisj2 d hdR d' hd'R
              · cases b? with
                | none => exact (hwrap1 (wrapEscapeBoxPure bsR body)).trans (hwrap2 body)
                | some b => exact (hwrap1 (wrapEscapeBoxPure bsR body)).trans (hwrap2 body)

/-- Mirror of `wrapBorrowedBoxDecs_sound` at a fixed `Φ`: `"lean_native_dec_box"` is a
    built-in call (`FuncEnv.callTarget?_builtin`), so `evalCodeF` peels it cleanly. -/
theorem wrapBorrowedBoxDecs_soundF (Φ : FuncEnv) (fuel : Nat) (hst : HeapState) :
    ∀ (decs : List (VarId × VarId)) (venv : VarEnv) (body : LNIRCode),
      (∀ d ∈ decs, (venv d.2).isSome = true) →
      (∀ d ∈ decs, ∀ d' ∈ decs, d.1 ≠ d'.2) →
      evalCodeF Φ (fuel + 1) venv hst (wrapBorrowedBoxDecsPure decs body) =
      evalCodeF Φ (fuel + 1) (bindDecTmps venv decs) hst body
  | [], _, _, _, _ => rfl
  | (tmp, b) :: rest, venv, body, hbound, hdisj => by
    dsimp only [wrapBorrowedBoxDecsPure, bindDecTmps]
    have hbSome : (venv b).isSome = true := hbound (tmp, b) (.head _)
    cases hvb : venv b with
    | none => rw [hvb] at hbSome; exact nomatch hbSome
    | some vb =>
      have hnt : FuncEnv.callTarget? Φ (.call "lean_native_dec_box" [b] .unit false) = none :=
        FuncEnv.callTarget?_builtin (by decide) Φ [b] .unit
      rw [evalCodeF_letBind_evalExpr hnt]
      have he : evalExpr venv hst (.call "lean_native_dec_box" [b] .unit false) = .ok (.unit, hst) := by
        unfold evalExpr; dsimp only [evalVarList]; rw [hvb]; rfl
      rw [he]
      exact wrapBorrowedBoxDecs_soundF Φ fuel hst rest (venv.bind tmp .unit) body
        (fun d hd => by
          have hne : d.2 ≠ tmp := (hdisj (tmp, b) (.head _) d (.tail _ hd)).symm
          dsimp only [VarEnv.bind]; rw [nat_beq_false hne]
          exact hbound d (.tail _ hd))
        (fun d hd d' hd' => hdisj d (.tail _ hd) d' (.tail _ hd'))

/-- Mirror of `allocZeroScalarSlotsPure_rel`'s wrap conjunct carrier at a fixed `Φ`: the
    zero-slot wrapper peels through `evalCodeF` exactly as through `evalCode`, because
    every wrapped binding is a `.scalar` expression (`callTarget?` misses by `rfl`). -/
theorem allocZeroScalarSlotsPure_relF (Φ : FuncEnv) :
    ∀ (slots : List (Option Nat × LNIRType)) (st : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
      (fuel : Nat) (hst : HeapState),
      BridgeStateInv st lenv venv →
      ∃ venvZ,
        BridgeStateInv (allocZeroScalarSlotsPure st slots).2 lenv venvZ ∧
        (∀ u, u < st.nextVarId → venvZ u = venv u) ∧
        evalVarList venvZ ((allocZeroScalarSlotsPure st slots).1.map Prod.fst) =
          .ok (slots.map fun _ => Val.u64 0) ∧
        ∀ body, evalCodeF Φ (fuel + 1) venv hst
            (wrapZeroScalarSlotsPure (allocZeroScalarSlotsPure st slots).1 body) =
          evalCodeF Φ (fuel + 1) venvZ hst body
  | [], st, _, venv, _, _, hinv =>
    ⟨venv, hinv, fun _ _ => rfl, rfl, fun _ => rfl⟩
  | (_, sTy) :: rest, st, lenv, venv, fuel, hst, hinv => by
    dsimp only [allocZeroScalarSlotsPure, wrapZeroScalarSlotsPure]
    rcases freshVar_spec st sTy with ⟨hfv1, hfvNext, _, _, _, _⟩
    let z := (st.freshVar sTy).1
    let st1 := (st.freshVar sTy).2
    let venv1 := venv.bind z (.u64 0)
    have hinv1 : BridgeStateInv st1 lenv venv1 :=
      bridgeInv_freshVar st lenv venv sTy (.u64 0) hinv
    rcases allocZeroScalarSlotsPure_relF Φ rest st1 lenv venv1 fuel hst hinv1 with
      ⟨venvZ, hinvZ, hagree1, hvlRest, hwrapRest⟩
    have hzLt1 : z < st1.nextVarId := by
      dsimp only [z, st1]; rw [hfv1, hfvNext]; exact Nat.lt_succ_self _
    have hzZ : venvZ z = some (.u64 0) :=
      (hagree1 z hzLt1).trans (VarEnv.bind_self venv z (.u64 0))
    refine ⟨venvZ, hinvZ, fun u hu => ?_, ?_, fun body => ?_⟩
    · have huLtZ : u < z := by dsimp only [z]; rw [hfv1]; exact hu
      have huLt1 : u < st1.nextVarId := Nat.lt_trans huLtZ hzLt1
      exact (hagree1 u huLt1).trans (venv_bind_fresh venv z u huLtZ (.u64 0))
    · dsimp only [List.map, evalVarList]
      rw [hzZ, hvlRest]
    · rw [evalCodeF_letBind_evalExpr rfl]
      dsimp only [evalExpr, evalScalarExpr]
      exact hwrapRest body

/-- Mirror of `evalCode_ite_asBool` (JpTag) at a fixed `Φ`. -/
private theorem evalCodeF_ite_asBool (Φ : FuncEnv) (fuel : Nat) (venv : VarEnv) (hst : HeapState)
    (condVar : VarId) (cond : Val) (b : Bool) (thenB elseB : LNIRCode)
    (hcond : venv condVar = some cond) (hb : asBool cond = .ok b) :
    evalCodeF Φ fuel venv hst (.ite condVar thenB elseB) =
      if b then evalCodeF Φ fuel venv hst thenB else evalCodeF Φ fuel venv hst elseB := by
  rw [evalCodeF.eq_def]
  simp only []
  rw [hcond]
  cases cond with
  | bool b0 =>
    injection hb with heq; subst b0
    cases b <;> rfl
  | u64 n => injection hb with heq; subst b; rfl
  | u256 w => injection hb with heq; subst b; rfl
  | _ => exact nomatch hb

/-- Mirror of `tag_branch_sound` (JpTag) with both environments threaded: the branch
    continuations now evaluate under `evalStepF Δ` on the source side and the lowered
    branch code under `evalCodeF Φ`; the lowering side is unchanged. -/
theorem tag_branch_soundF (Δ : DeclEnv) (Φ : FuncEnv)
    (fuel : Nat) (ctx : RealBridgeCtx) (lenv envIn : LEnv)
    (venv : VarEnv) (hst hst' : HeapState) (v cond : Val)
    (condVar : VarId) (condTy : LNIRType) (cidx : Nat) (isBool : Bool) (idx : Nat)
    (discr? : Option Lean.FVarId) (rest : List (Lean.Compiler.LCNF.Alt .impure))
    (altCode : Lean.Compiler.LCNF.Code .impure)
    (yesCode noCode code : LNIRCode) (st2 st' : RealBridgeState)
    (hi1 : lnirTypeEq condTy .i1 = true → isBool = true)
    (hcondV : venv condVar = some cond)
    (hyes : ∀ venvY, (∀ u, u < st2.nextVarId → venvY u = venv u) →
      evalStepF Δ fuel ctx envIn hst (.inl altCode) = .ok (v, hst') →
      evalCodeF Φ (fuel + 1) venvY hst yesCode = .ok (v, hst'))
    (hno : ∀ venvN, (∀ u, u < st2.nextVarId → venvN u = venv u) →
      evalStepF Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest)) = .ok (v, hst') →
      evalCodeF Φ (fuel + 1) venvN hst noCode = .ok (v, hst'))
    (hbr : (if isBool || lnirTypeEq condTy .i1 then
        (Except.ok ((lowerTagBranchPure condVar condTy cidx isBool 0 yesCode noCode).1, st2) :
          Except String (LNIRCode × RealBridgeState))
      else
        Except.ok ((lowerTagBranchPure condVar condTy cidx isBool (st2.freshVar .i1).1 yesCode noCode).1,
          (st2.freshVar .i1).2)) = Except.ok (code, st'))
     (hev : (if isBool then
         match asBool cond with
         | .ok b =>
           if cidx == 0 then
             if b then evalStepF Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
             else evalStepF Δ fuel ctx envIn hst (.inl altCode)
           else if cidx == 1 then
             if b then evalStepF Δ fuel ctx envIn hst (.inl altCode)
             else evalStepF Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
           else evalStepF Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
         | .error e => .error e
       else
         match cond with
         | .u64 n =>
           if n == cidx.toUInt64 then evalStepF Δ fuel ctx envIn hst (.inl altCode)
           else evalStepF Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
         | _ => .error (.typeError "evalBinOp: invalid operand types")) = .ok (v, hst')) :
     evalCodeF Φ (fuel + 1) venv hst code = .ok (v, hst') := by
  cases isBool
  · have hnotI1 : lnirTypeEq condTy .i1 = false := by
      cases h : lnirTypeEq condTy .i1
      · rfl
      · exact nomatch hi1 h
    rw [hnotI1] at hbr
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, lowerTagBranchPure, hnotI1] at hbr hev
    injection hbr with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    cases cond with
    | u64 n =>
      rw [evalCodeF_letBind_evalExpr rfl]
      rw [(freshVar_spec st2 .i1).1]
      dsimp only [evalExpr, evalScalarExpr]; rw [hcondV]; dsimp only [evalBinOp, ↓reduceIte]
      let cmpVar := st2.nextVarId
      cases hn : (n == cidx.toUInt64) <;> simp only [hn, Bool.false_eq_true, ↓reduceIte] at hev ⊢
      · rw [evalCodeF.eq_def]; simp only []
        rw [VarEnv.bind_self]
        exact hno (venv.bind cmpVar (.bool false))
          (fun u hu => venv_bind_fresh venv cmpVar u hu (.bool false)) hev
      · rw [evalCodeF.eq_def]; simp only []
        rw [VarEnv.bind_self]
        exact hyes (venv.bind cmpVar (.bool true))
          (fun u hu => venv_bind_fresh venv cmpVar u hu (.bool true)) hev
    | _ => exact nomatch hev
  · simp only [Bool.true_or, ↓reduceIte, lowerTagBranchPure] at hbr hev
    injection hbr with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
    cases hab : asBool cond with
    | error _ => rw [hab] at hev; exact nomatch hev
    | ok b =>
      rw [hab] at hev
      cases hc0 : (cidx == 0)
      · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hev ⊢
        cases hc1 : (cidx == 1)
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hev ⊢
          exact hno venv (fun _ _ => rfl) hev
        · simp only [hc1, ↓reduceIte] at hev ⊢
          rw [evalCodeF_ite_asBool Φ (fuel + 1) venv hst condVar cond b yesCode noCode hcondV hab]
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hev ⊢
          · exact hno venv (fun _ _ => rfl) hev
          · exact hyes venv (fun _ _ => rfl) hev
      · simp only [hc0, ↓reduceIte] at hev ⊢
        rw [evalCodeF_ite_asBool Φ (fuel + 1) venv hst condVar cond b noCode yesCode hcondV hab]
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hev ⊢
        · exact hyes venv (fun _ _ => rfl) hev
        · exact hno venv (fun _ _ => rfl) hev

/-- Mirror of `lowerStepInr_sound` (StepCases) with both environments threaded; the
    induction hypothesis is a parameter exactly as in L1, so the call rule never appears
    here — a sibling instantiates it with its own `ih`. -/
theorem lowerStepInr_soundF (Δ : DeclEnv) (Φ : FuncEnv) (fuel : Nat) (ctx : RealBridgeCtx)
    (ih : ∀ (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
      (target : Lean.Compiler.LCNF.Code .impure ⊕
        (VarId × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure)))
      (code : LNIRCode),
      BridgeStateInv st lenv venv →
      (∀ f, lenv.funcs f = none) →
      lowerImpureStepPure fuel ctx st target = .ok (code, st') →
      (match target with
       | .inl c => evalStepF Δ fuel ctx lenv hst (.inl c) = .ok (v, hst')
       | .inr (condVar, isBool, idx, discr?, alts) =>
         condVar < st.nextVarId ∧
         (∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) ∧
         (lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true) ∧
         ∃ cond, venv condVar = some cond ∧
           evalStepF Δ fuel ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) →
      evalCodeF Φ fuel venv hst code = .ok (v, hst'))
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (condVar : VarId) (isBool : Bool) (idx : Nat) (discr? : Option Lean.FVarId)
    (alts : List (Lean.Compiler.LCNF.Alt .impure)) (code : LNIRCode) (cond : Val)
    (hinv : BridgeStateInv st lenv venv)
    (hfuncs : ∀ f, lenv.funcs f = none)
    (h_lower : lowerImpureStepPure (fuel + 1) ctx st (.inr (condVar, isBool, idx, discr?, alts)) = .ok (code, st'))
    (hcondLt : condVar < st.nextVarId)
    (hdiscr : ∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true)
    (hi1 : lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true)
    (hcondV : venv condVar = some cond)
    (h_eval : evalStepF Δ (fuel + 1) ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) :
    evalCodeF Φ (fuel + 1) venv hst code = .ok (v, hst') := by
  dsimp only [lowerImpureStepPure] at h_lower
  rw [evalStepF.eq_def] at h_eval
  simp only at h_eval
  cases alts with
  | nil => exact nomatch h_eval
  | cons alt rest =>
    cases rest with
    | nil =>
      cases alt with
      | alt cn ps c _ =>
        dsimp only at h_lower h_eval
        cases hemp : (!ps.isEmpty) <;> simp only [hemp, ↓reduceIte, Bool.false_eq_true] at h_lower
        · exact evalCodeF_fuel_mono_step Φ fuel code venv hst v hst'
            (ih st st' lenv venv hst hst' v (.inl c) code hinv hfuncs h_lower h_eval)
        · exact nomatch h_lower
      | ctorAlt info c _ =>
        dsimp only at h_lower h_eval
        rcases discr_env_inv st lenv venv discr? info.name hinv hdiscr with ⟨hinvIn, _⟩
        change (match lowerImpureStepPure fuel ctx
            (match discr?.bind st.lookupFVar? with
             | some dv => st.setActiveCtor dv info.name | none => st)
            (.inl c) with
          | Except.ok (c0, stOut) =>
            Except.ok (c0,
                ({ stOut with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                : RealBridgeState))
          | Except.error e => Except.error e) = Except.ok (code, st') at h_lower
        cases hc : lowerImpureStepPure fuel ctx
            (match discr?.bind st.lookupFVar? with
             | some dv => st.setActiveCtor dv info.name | none => st)
            (.inl c) with
        | error _ => rw [hc] at h_lower; exact nomatch h_lower
        | ok pr =>
          rw [hc] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
          exact evalCodeF_fuel_mono_step Φ fuel pr.1 venv hst v hst'
            (ih _ pr.2 _ venv hst hst' v (.inl c) pr.1 hinvIn
              (envIn_funcs_none hfuncs discr? info.name) hc h_eval)
      | default c =>
        exact evalCodeF_fuel_mono_step Φ fuel code venv hst v hst'
          (ih _ st' _ venv hst hst' v (.inl c) code (default_env_inv ctx st lenv venv discr? hinv hdiscr)
            (defaultEnv_funcs_none hfuncs ctx discr?) h_lower h_eval)
    | cons alt2 rest2 =>
      cases alt with
      | default c =>
        exact evalCodeF_fuel_mono_step Φ fuel code venv hst v hst'
          (ih _ st' _ venv hst hst' v (.inl c) code (default_env_inv ctx st lenv venv discr? hinv hdiscr)
            (defaultEnv_funcs_none hfuncs ctx discr?) h_lower h_eval)
      | ctorAlt info c _ =>
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower
        dsimp only at h_eval
        rcases discr_env_inv st lenv venv discr? info.name hinv hdiscr with ⟨hinvIn, hnextIn, htyIn⟩
        cases hD : discr?.bind st.lookupFVar? with
        | none =>
          rw [hD] at h_lower hinvIn hnextIn htyIn; dsimp only at h_lower hinvIn hnextIn htyIn
          cases h1 : lowerImpureStepPure fuel ctx st (.inl c) with
          | error _ => rw [h1] at h_lower; exact nomatch h_lower
          | ok p1 =>
            rw [h1] at h_lower; rcases p1 with ⟨yesCode, st1⟩; dsimp only at h_lower
            rcases lowerImpureStepPure_mono fuel ctx st st1 (.inl c) yesCode h1 with ⟨hn1, ht1⟩
            have hinv1R : BridgeStateInv
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                lenv venv :=
              bridgeInv_ext st _ lenv venv hinv hn1 (fun u hu => ht1 u hu) rfl (fun _ _ => rfl) rfl
            have hinvNo : BridgeStateInv
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                (lenv.ctorAltNo discr? info.name) venv := by
              have h0 := ctorAltNo_env_inv st
                  { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                  lenv venv discr? info.name hinv hinv1R rfl hdiscr
              rw [hD] at h0; exact h0
            cases h2 : lowerImpureStepPure fuel ctx
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) with
            | error _ => rw [h2] at h_lower; exact nomatch h_lower
            | ok p2 =>
              rw [h2] at h_lower; rcases p2 with ⟨noCode, st2⟩; dsimp only at h_lower
              rcases lowerImpureStepPure_mono fuel ctx
                  { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                  st2 (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode h2 with ⟨hn2, _⟩
              have hgeBase : st.nextVarId ≤ st2.nextVarId := Nat.le_trans hn1 hn2
              have hyes : ∀ venvY, (∀ u, u < st2.nextVarId → venvY u = venv u) →
                  evalStepF Δ fuel ctx
                    (match discr? with
                     | some dx => if (lenv.vals dx).isSome then lenv.withCtor dx info.name else lenv
                     | none => lenv)
                    hst (.inl c) = .ok (v, hst') →
                  evalCodeF Φ (fuel + 1) venvY hst yesCode = .ok (v, hst') := by
                intro venvY hge hev
                exact evalCodeF_fuel_mono_step Φ fuel yesCode venvY hst v hst'
                  (ih st st1 _ venvY hst hst' v (.inl c) yesCode
                    (bridgeInv_venv_agree st _ venv venvY hinvIn
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hgeBase)))
                    (envIn_funcs_none hfuncs discr? info.name) h1 hev)
              have hno : ∀ venvN, (∀ u, u < st2.nextVarId → venvN u = venv u) →
                  evalStepF Δ fuel ctx (lenv.ctorAltNo discr? info.name) hst
                      (.inr (cond, isBool, idx + 1, discr?, alt2 :: rest2)) =
                    .ok (v, hst') →
                  evalCodeF Φ (fuel + 1) venvN hst noCode = .ok (v, hst') := by
                intro venvN hge hev
                exact evalCodeF_fuel_mono_step Φ fuel noCode venvN hst v hst'
                  (ih { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                    st2 (lenv.ctorAltNo discr? info.name) venvN hst hst' v
                    (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode
                    (bridgeInv_venv_agree _ _ venv venvN hinvNo
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hn2)))
                    (ctorAltNo_funcs_none hfuncs discr? info.name) h2
                    ⟨Nat.lt_of_lt_of_le hcondLt hn1, fun dx hdx => by
                      have := hdiscr dx hdx
                      change (st.lookupFVar? dx).isSome = true at this
                      simp only [RealBridgeState.lookupFVar?]; exact this,
                     fun h => hi1 (by
                       have hty1R : st1.getVarType condVar = st.getVarType condVar := ht1 condVar hcondLt
                       change lnirTypeEq (st1.getVarType condVar) .i1 = true at h
                       rw [hty1R] at h; exact h),
                     cond, by rw [hge condVar (Nat.lt_of_lt_of_le hcondLt hgeBase)]; exact hcondV, hev⟩)
              exact tag_branch_soundF Δ Φ fuel ctx (lenv.ctorAltNo discr? info.name)
                (match discr? with
                 | some dx => if (lenv.vals dx).isSome then lenv.withCtor dx info.name else lenv
                 | none => lenv)
                venv hst hst' v cond condVar
                (st.getVarType condVar) info.cidx isBool idx discr? (alt2 :: rest2) c
                yesCode noCode code st2 st' hi1 hcondV hyes hno h_lower h_eval
        | some dv =>
          rw [hD] at h_lower hinvIn hnextIn htyIn; dsimp only at h_lower hinvIn hnextIn htyIn
          let stIn := st.setActiveCtor dv info.name
          cases h1 : lowerImpureStepPure fuel ctx stIn (.inl c) with
          | error _ => rw [h1] at h_lower; exact nomatch h_lower
          | ok p1 =>
            rw [h1] at h_lower; rcases p1 with ⟨yesCode, st1⟩; dsimp only at h_lower
            rcases lowerImpureStepPure_mono fuel ctx stIn st1 (.inl c) yesCode h1 with ⟨hn1, ht1⟩
            have hbase1 : st.nextVarId ≤ st1.nextVarId := hn1
            have hinv1R : BridgeStateInv
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                lenv venv :=
              bridgeInv_ext st _ lenv venv hinv hbase1
                (fun u hu => ht1 u hu) rfl (fun _ _ => rfl) rfl
            have hinvNo : BridgeStateInv
                (({ st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor,
                             jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm } : RealBridgeState).addExcluded
                    dv info.name)
                (lenv.ctorAltNo discr? info.name) venv := by
              have h0 := ctorAltNo_env_inv st
                  { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                  lenv venv discr? info.name hinv hinv1R rfl hdiscr
              rw [hD] at h0; exact h0
            cases h2 : lowerImpureStepPure fuel ctx
                (({ st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor,
                             jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm } : RealBridgeState).addExcluded
                    dv info.name)
                (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) with
            | error _ => rw [h2] at h_lower; exact nomatch h_lower
            | ok p2 =>
              rw [h2] at h_lower; rcases p2 with ⟨noCode, st2⟩; dsimp only at h_lower
              rcases lowerImpureStepPure_mono fuel ctx
                  (({ st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor,
                               jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm } : RealBridgeState).addExcluded
                      dv info.name)
                  st2 (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode h2 with ⟨hn2, _⟩
              have hgeBase : st.nextVarId ≤ st2.nextVarId := Nat.le_trans hbase1 hn2
              have hyes : ∀ venvY, (∀ u, u < st2.nextVarId → venvY u = venv u) →
                  evalStepF Δ fuel ctx
                    (match discr? with
                     | some dx => if (lenv.vals dx).isSome then lenv.withCtor dx info.name else lenv
                     | none => lenv)
                    hst (.inl c) = .ok (v, hst') →
                  evalCodeF Φ (fuel + 1) venvY hst yesCode = .ok (v, hst') := by
                intro venvY hge hev
                exact evalCodeF_fuel_mono_step Φ fuel yesCode venvY hst v hst'
                  (ih stIn st1 _ venvY hst hst' v (.inl c) yesCode
                    (bridgeInv_venv_agree stIn _ venv venvY hinvIn
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hgeBase)))
                    (envIn_funcs_none hfuncs discr? info.name) h1 hev)
              have hno : ∀ venvN, (∀ u, u < st2.nextVarId → venvN u = venv u) →
                  evalStepF Δ fuel ctx (lenv.ctorAltNo discr? info.name) hst
                      (.inr (cond, isBool, idx + 1, discr?, alt2 :: rest2)) =
                    .ok (v, hst') →
                  evalCodeF Φ (fuel + 1) venvN hst noCode = .ok (v, hst') := by
                intro venvN hge hev
                exact evalCodeF_fuel_mono_step Φ fuel noCode venvN hst v hst'
                  (ih
                      (({ st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor,
                                   jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm } : RealBridgeState).addExcluded
                          dv info.name)
                    st2 (lenv.ctorAltNo discr? info.name) venvN hst hst' v
                    (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode
                    (bridgeInv_venv_agree _ _ venv venvN hinvNo
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hn2)))
                    (ctorAltNo_funcs_none hfuncs discr? info.name) h2
                    ⟨Nat.lt_of_lt_of_le hcondLt hbase1, fun dx hdx => by
                      have := hdiscr dx hdx
                      change (st.lookupFVar? dx).isSome = true at this
                      simp only [RealBridgeState.lookupFVar?, RealBridgeState.addExcluded]; exact this,
                     fun h => hi1 (by
                       have hty1R : st1.getVarType condVar = st.getVarType condVar := ht1 condVar hcondLt
                       change lnirTypeEq (st1.getVarType condVar) .i1 = true at h
                       rw [hty1R] at h; exact h),
                     cond, by rw [hge condVar (Nat.lt_of_lt_of_le hcondLt hgeBase)]; exact hcondV, hev⟩)
              exact tag_branch_soundF Δ Φ fuel ctx (lenv.ctorAltNo discr? info.name)
                (match discr? with
                 | some dx => if (lenv.vals dx).isSome then lenv.withCtor dx info.name else lenv
                 | none => lenv)
                venv hst hst' v cond condVar
                (st.getVarType condVar) info.cidx isBool idx discr? (alt2 :: rest2) c
                yesCode noCode code st2 st' hi1 hcondV hyes hno h_lower h_eval
      | alt ctorName params c _ =>
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw,
          MonadExceptOf.throw, throwThe] at h_lower
        dsimp only at h_eval
        cases hemp : (!params.isEmpty) <;> simp only [hemp, ↓reduceIte, Bool.false_eq_true] at h_lower
        · cases h1 : lowerImpureStepPure fuel ctx st (.inl c) with
          | error _ => rw [h1] at h_lower; exact nomatch h_lower
          | ok p1 =>
            rw [h1] at h_lower; rcases p1 with ⟨yesCode, st1⟩; dsimp only at h_lower
            rcases lowerImpureStepPure_mono fuel ctx st st1 (.inl c) yesCode h1 with ⟨hn1, ht1⟩
            have hinv1R : BridgeStateInv
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                lenv venv :=
              bridgeInv_ext st _ lenv venv hinv hn1
                (fun u hu => by change st1.getVarType u = st.getVarType u; exact ht1 u hu) rfl
                (fun _ _ => rfl) rfl
            cases h2 : lowerImpureStepPure fuel ctx
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) with
            | error _ => rw [h2] at h_lower; exact nomatch h_lower
            | ok p2 =>
              rw [h2] at h_lower; rcases p2 with ⟨noCode, st2⟩; dsimp only at h_lower
              rcases lowerImpureStepPure_mono fuel ctx
                  { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                  st2 (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode h2 with ⟨hn2, ht2⟩
              have hcondLt2 : condVar < st2.nextVarId := Nat.lt_of_lt_of_le hcondLt (Nat.le_trans hn1 hn2)
              have hgeBase : st.nextVarId ≤ st2.nextVarId := Nat.le_trans hn1 hn2
              have hyes : ∀ venvY, (∀ u, u < st2.nextVarId → venvY u = venv u) →
                  evalStepF Δ fuel ctx lenv hst (.inl c) = .ok (v, hst') →
                  evalCodeF Φ (fuel + 1) venvY hst yesCode = .ok (v, hst') := by
                intro venvY hge hev
                exact evalCodeF_fuel_mono_step Φ fuel yesCode venvY hst v hst'
                  (ih st st1 lenv venvY hst hst' v (.inl c) yesCode
                    (bridgeInv_venv_agree st lenv venv venvY hinv
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hgeBase))) hfuncs h1 hev)
              have hno : ∀ venvN, (∀ u, u < st2.nextVarId → venvN u = venv u) →
                  evalStepF Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, alt2 :: rest2)) =
                    .ok (v, hst') →
                  evalCodeF Φ (fuel + 1) venvN hst noCode = .ok (v, hst') := by
                intro venvN hge hev
                exact evalCodeF_fuel_mono_step Φ fuel noCode venvN hst v hst'
                  (ih { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded, rawImm := st.rawImm }
                    st2 lenv venvN hst hst' v
                    (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode
                    (bridgeInv_venv_agree _ lenv venv venvN hinv1R
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hn2))) hfuncs h2
                    ⟨Nat.lt_of_lt_of_le hcondLt hn1, fun dx hdx => by
                      have := hdiscr dx hdx
                      change (st.lookupFVar? dx).isSome = true at this
                      simp only [RealBridgeState.lookupFVar?]; exact this,
                     fun h => hi1 (by
                       have hty1R : st1.getVarType condVar = st.getVarType condVar := ht1 condVar hcondLt
                       change lnirTypeEq (st1.getVarType condVar) .i1 = true at h
                       rw [hty1R] at h; exact h),
                     cond, by rw [hge condVar (Nat.lt_of_lt_of_le hcondLt hgeBase)]; exact hcondV, hev⟩)
              exact tag_branch_soundF Δ Φ fuel ctx lenv lenv venv hst hst' v cond condVar
                (st.getVarType condVar) ((ctx.findNullaryCtor? ctorName).getD idx) isBool idx discr?
                (alt2 :: rest2) c yesCode noCode code st2 st' hi1 hcondV hyes hno
                h_lower h_eval
        · exact nomatch h_lower

/-- Mirror of `evalCtorWriteStep_sound` (StepCases) at a fixed `Φ`: the two wrapped
    bindings peel through the unfolding equation (`.scalar` by `rfl`, the
    `lean_native_ctor_set*` intrinsic by the unconditional builtin-filter fact
    `FuncEnv.callTarget?_builtin`) — no admitted-names hypothesis is needed here; the R
    twin is the one that takes `hres`. -/
theorem evalCtorWriteStep_soundF (Φ : FuncEnv)
    (fuel : Nat) (st : RealBridgeState) (venv : VarEnv)
    (hst hst1 hst' : HeapState) (v : Val) (objVid valVid : VarId) (objId : Nat)
    (slot : Nat) (yVal : Val) (isObj : Bool) (kCode : LNIRCode)
    (hobjLt : objVid < st.nextVarId) (hvalLt : valVid < st.nextVarId)
    (hvalV : venv objVid = some (.objPtr objId)) (hyValV : venv valVid = some yVal)
    (hwf : writeField hst objId (slot.toUInt64).toNat yVal isObj = .ok hst1)
    (hkEval : evalCodeF Φ (fuel + 1)
      ((venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)).bind ((st.freshVar .i64).2.freshVar .unit).1 .unit)
      hst1 kCode = .ok (v, hst')) :
    evalCodeF Φ (fuel + 1) venv hst
      (.letBind (st.freshVar .i64).1 .i64 (.scalar (.constU64 slot.toUInt64))
        (.letBind ((st.freshVar .i64).2.freshVar .unit).1 .unit
          (.call (if isObj then "lean_native_ctor_set" else "lean_native_ctor_set_scalar")
            [objVid, (st.freshVar .i64).1, valVid] .unit false) kCode)) =
      .ok (v, hst') := by
  have hidxId : (st.freshVar .i64).1 = st.nextVarId := (freshVar_spec st .i64).1
  have hobjV1 : (venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)) objVid = some (.objPtr objId) := by
    rw [hidxId, venv_bind_fresh venv st.nextVarId objVid hobjLt]
    exact hvalV
  have hvalV1 : (venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)) valVid = some yVal := by
    rw [hidxId, venv_bind_fresh venv st.nextVarId valVid hvalLt]
    exact hyValV
  have hidxV1 : (venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)) (st.freshVar .i64).1 =
      some (.u64 slot.toUInt64) :=
    VarEnv.bind_self _ _ _
  have hvl : evalVarList (venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64))
      [objVid, (st.freshVar .i64).1, valVid] =
      .ok [.objPtr objId, .u64 slot.toUInt64, yVal] := by
    simp only [evalVarList, hobjV1, hidxV1, hvalV1]
  have hcall : evalExpr (venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)) hst
      (.call (if isObj then "lean_native_ctor_set" else "lean_native_ctor_set_scalar")
        [objVid, (st.freshVar .i64).1, valVid] .unit false) = .ok (.unit, hst1) := by
    cases isObj
    · dsimp only [Bool.false_eq_true, ↓reduceIte, evalExpr]
      rw [hvl]
      change (hst.writeHeapObjFieldExclusive objId (slot.toUInt64).toNat yVal false).map (Val.unit, ·) =
        .ok (Val.unit, hst1)
      unfold writeField at hwf
      rw [hwf]; rfl
    · dsimp only [↓reduceIte, evalExpr]
      rw [hvl]
      change (hst.writeHeapObjFieldExclusive objId (slot.toUInt64).toNat yVal true).map (Val.unit, ·) =
        .ok (Val.unit, hst1)
      unfold writeField at hwf
      rw [hwf]; rfl
  rw [evalCodeF_letBind_evalExpr rfl]
  dsimp only [evalExpr, evalScalarExpr]
  rw [evalCodeF_letBind_evalExpr
    (FuncEnv.callTarget?_builtin
      (fn := if isObj then "lean_native_ctor_set" else "lean_native_ctor_set_scalar")
      (by cases isObj <;> first | rfl | decide) Φ
      [objVid, (st.freshVar .i64).1, valVid] .unit)]
  rw [hcall]
  exact hkEval

/-- Mirror of `lowerSetTag_sound` (CtorScalarCall) with both environments threaded. -/
theorem lowerSetTag_soundF (Δ : DeclEnv) (Φ : FuncEnv)
    (fuel : Nat) (ctx : RealBridgeCtx)
    (ih : ∀ (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
      (target : Lean.Compiler.LCNF.Code .impure ⊕
        (VarId × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure)))
      (code : LNIRCode),
      BridgeStateInv st lenv venv →
      (∀ f, lenv.funcs f = none) →
      lowerImpureStepPure fuel ctx st target = .ok (code, st') →
      (match target with
       | .inl c => evalStepF Δ fuel ctx lenv hst (.inl c) = .ok (v, hst')
       | .inr (condVar, isBool, idx, discr?, alts) =>
         condVar < st.nextVarId ∧
         (∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) ∧
         (lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true) ∧
         ∃ cond, venv condVar = some cond ∧
           evalStepF Δ fuel ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) →
      evalCodeF Φ fuel venv hst code = .ok (v, hst'))
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (x : Lean.FVarId) (cidx : Nat) (k : Lean.Compiler.LCNF.Code .impure)
    (himp : Lean.Compiler.LCNF.Purity.impure = .impure) (code : LNIRCode)
    (hinv : BridgeStateInv st lenv venv)
    (hfuncs : ∀ f, lenv.funcs f = none)
    (h_lower : lowerImpureStepPure (fuel + 1) ctx st (.inl (.setTag x cidx k himp)) = .ok (code, st'))
    (h_eval : evalStepF Δ (fuel + 1) ctx lenv hst (.inl (.setTag x cidx k himp)) = .ok (v, hst')) :
    evalCodeF Φ (fuel + 1) venv hst code = .ok (v, hst') := by
  dsimp only [lowerImpureStepPure] at h_lower
  rw [evalStepF.eq_def] at h_eval
  simp only at h_eval
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    MonadExcept.throw, MonadExceptOf.throw, throwThe] at h_lower
  cases hv : st.lookupBoundFVar x <;> rw [hv] at h_lower
  · exact nomatch h_lower
  · rename_i objVid; dsimp only at h_lower
    rcases lookupBoundFVar_inv st lenv venv x objVid hinv hv with
      ⟨hluX, hobjLt, ⟨val, hvalL, hvalV⟩, _, hctorL⟩
    rw [hvalL] at h_eval
    cases hhp : (!(ctx.allowStage1DHeap && isHeapPtrType (st.getVarType objVid))) <;>
      simp only [hhp, ↓reduceIte, Bool.false_eq_true] at h_lower
    · have hresEq : lenv.resolveCtor? ctx x = st.resolveHeapCtor? ctx objVid x := by
        dsimp [LEnv.resolveCtor?, RealBridgeState.resolveHeapCtor?]; rw [hctorL]
      rw [hresEq] at h_eval
      let nextCtor? : Option Lean.Name :=
        match st.resolveHeapCtor? ctx objVid x with
        | some cur => if ctx.hasSiblingEntry cur then ctx.findSiblingCtor? cur cidx else none
        | none => none
      let st1 := st.setActiveCtorOpt objVid nextCtor?
      let st2 := (st1.freshVar .i64).2
      let st3 := (st2.freshVar .unit).2
      have h_lower' :
          ∃ pk, lowerImpureStepPure fuel ctx st3 (.inl k) = .ok pk ∧
            code = .letBind (st1.freshVar .i64).1 .i64 (.scalar (.constU64 cidx.toUInt64))
              (.letBind (st2.freshVar .unit).1 .unit
                (.call "lean_native_ctor_set_tag" [objVid, (st1.freshVar .i64).1] .unit false) pk.1) ∧
            st' = pk.2 := by
        dsimp only [st1, st2, st3, nextCtor?]
        cases hrc : st.resolveHeapCtor? ctx objVid x
        · rw [hrc] at h_lower; dsimp only at h_lower ⊢
          cases hk : lowerImpureStepPure fuel ctx
              (((st.setActiveCtorOpt objVid none).freshVar .i64).2.freshVar .unit).2 (.inl k)
          · rw [hk] at h_lower; exact nomatch h_lower
          · rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hc, hs⟩
            exact ⟨_, rfl, hc.symm, hs.symm⟩
        · rename_i cur
          rw [hrc] at h_lower; dsimp only at h_lower ⊢
          cases hhs : ctx.hasSiblingEntry cur
          · rw [hhs] at h_lower; simp only [Bool.false_eq_true, ↓reduceIte] at h_lower ⊢
            cases hk : lowerImpureStepPure fuel ctx
                (((st.setActiveCtorOpt objVid none).freshVar .i64).2.freshVar .unit).2 (.inl k)
            · rw [hk] at h_lower; exact nomatch h_lower
            · rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hc, hs⟩
              exact ⟨_, rfl, hc.symm, hs.symm⟩
          · rw [hhs] at h_lower; simp only [↓reduceIte] at h_lower ⊢
            cases hfs : ctx.findSiblingCtor? cur cidx
            · rw [hfs] at h_lower; dsimp only at h_lower ⊢
              cases hk : lowerImpureStepPure fuel ctx
                  (((st.setActiveCtorOpt objVid none).freshVar .i64).2.freshVar .unit).2 (.inl k)
              · rw [hk] at h_lower; exact nomatch h_lower
              · rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hc, hs⟩
                exact ⟨_, rfl, hc.symm, hs.symm⟩
            · rename_i nextC
              rw [hfs] at h_lower; dsimp only at h_lower ⊢
              cases hk : lowerImpureStepPure fuel ctx
                  (((st.setActiveCtorOpt objVid (some nextC)).freshVar .i64).2.freshVar .unit).2 (.inl k)
              · rw [hk] at h_lower; exact nomatch h_lower
              · rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hc, hs⟩
                exact ⟨_, rfl, hc.symm, hs.symm⟩
      rcases h_lower' with ⟨pk, hk, rfl, rfl⟩
      cases val with
      | objPtr objId =>
        dsimp only at h_eval
        change (match hst.setHeapObjTagExclusive objId (cidx.toUInt64).toNat with
          | .ok st' => evalStepF Δ fuel ctx (lenv.withCtorOpt x nextCtor?) st' (.inl k)
          | .error e => .error e) = .ok (v, hst') at h_eval
        cases hset : hst.setHeapObjTagExclusive objId (cidx.toUInt64).toNat with
        | error _ => rw [hset] at h_eval; exact nomatch h_eval
        | ok hst1 =>
          rw [hset] at h_eval
          have hst1Next : st1.nextVarId = st.nextVarId := by
            dsimp only [st1]; cases nextCtor? <;> rfl
          have hinv1 : BridgeStateInv st1 (lenv.withCtorOpt x nextCtor?) venv :=
            bridgeInv_setActiveCtorOpt st lenv venv objVid nextCtor? x hinv hluX
          have hinv3 : BridgeStateInv st3 (lenv.withCtorOpt x nextCtor?)
              ((venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)).bind (st2.freshVar .unit).1 .unit) :=
            bridgeInv_freshVar st2 (lenv.withCtorOpt x nextCtor?)
              (venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)) .unit .unit
              (bridgeInv_freshVar st1 (lenv.withCtorOpt x nextCtor?) venv .i64 (.u64 cidx.toUInt64) hinv1)
          have hkEval := evalCodeF_fuel_mono_step Φ fuel pk.1
              ((venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)).bind (st2.freshVar .unit).1 .unit)
              hst1 v hst'
            (ih st3 pk.2 (lenv.withCtorOpt x nextCtor?)
              ((venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)).bind (st2.freshVar .unit).1 .unit)
              hst1 hst' v (.inl k) pk.1 hinv3 hfuncs hk h_eval)
          have htagId : (st1.freshVar .i64).1 = st.nextVarId :=
            (freshVar_spec st1 .i64).1.trans hst1Next
          have hobjV1 : (venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)) objVid =
              some (.objPtr objId) := by
            rw [htagId, venv_bind_fresh venv st.nextVarId objVid hobjLt]; exact hvalV
          have htagV1 : (venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)) (st1.freshVar .i64).1 =
              some (.u64 cidx.toUInt64) :=
            VarEnv.bind_self _ _ _
          have hcall : evalExpr (venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)) hst
              (.call "lean_native_ctor_set_tag" [objVid, (st1.freshVar .i64).1] .unit false) =
              .ok (.unit, hst1) := by
            have hvl : evalVarList (venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64))
                [objVid, (st1.freshVar .i64).1] =
                .ok [.objPtr objId, .u64 cidx.toUInt64] := by
              simp only [evalVarList, hobjV1, htagV1]
            dsimp only [evalExpr]; rw [hvl]
            change (hst.setHeapObjTagExclusive objId (cidx.toUInt64).toNat).map (Val.unit, ·) =
              .ok (Val.unit, hst1)
            rw [hset]; rfl
          rw [evalCodeF_letBind_evalExpr rfl]
          dsimp only [evalExpr, evalScalarExpr]
          rw [evalCodeF_letBind_evalExpr
            (FuncEnv.callTarget?_builtin (fn := "lean_native_ctor_set_tag")
              (by first | rfl | decide) Φ
              [objVid, (st1.freshVar .i64).1] .unit)]
          rw [hcall]
          exact hkEval
      | _ => exact nomatch h_eval
    · exact nomatch h_lower

/-- Mirror of `lowerLetNonScalarCtor_sound` (CtorScalarCall) with both environments.
    `hnc_src` is the source-side callTarget? miss (supplied by each caller: `rfl` for a
    non-`fap` value, the caller-map miss for a `fap` the lowering did not treat as a local
    call); the target-side miss for the abstract right-hand side comes from
    `FuncEnv.callTarget?_of_evalExpr_ok`. -/
private theorem lowerLetNonScalarCtor_soundF (Δ : DeclEnv) (Φ : FuncEnv)
    (fuel : Nat) (ctx : RealBridgeCtx)
    (ih : ∀ (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
      (target : Lean.Compiler.LCNF.Code .impure ⊕
        (VarId × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure)))
      (code : LNIRCode),
      BridgeStateInv st lenv venv →
      (∀ f, lenv.funcs f = none) →
      lowerImpureStepPure fuel ctx st target = .ok (code, st') →
      (match target with
       | .inl c => evalStepF Δ fuel ctx lenv hst (.inl c) = .ok (v, hst')
       | .inr (condVar, isBool, idx, discr?, alts) =>
         condVar < st.nextVarId ∧
         (∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) ∧
         (lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true) ∧
         ∃ cond, venv condVar = some cond ∧
           evalStepF Δ fuel ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) →
      evalCodeF Φ fuel venv hst code = .ok (v, hst'))
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (decl : Lean.Compiler.LCNF.LetDecl .impure) (k : Lean.Compiler.LCNF.Code .impure) (code : LNIRCode)
    (hinv : BridgeStateInv st lenv venv)
    (hfuncs : ∀ f, lenv.funcs f = none)
    (hnoScCtor : ∀ info args h, decl.value = .ctor info args h →
      (ctx.allowStage1DHeap && (info.usize > 0 || info.ssize > 0)) = false)
    (hnc_src : LeanNative.IR.RealLCNFCallSemantics.DeclEnv.callTarget? Δ ctx decl.value = none)
    (hfrag : outsideCallFragment ctx (lowerGroundImpureTypeWith ctx decl.type) decl.value = false)
    (h_lower : (do
      let rawDeclTy := lowerGroundImpureTypeWith ctx decl.type
      let (rhs, st1) ← lowerImpureLetValuePure ctx st decl.value rawDeclTy
      match rhs with
      | .allocCtor cidx argVars scVars =>
        let (argVars', boxBinds, st1b) ← escapeBoxListPure ctx st1 argVars
        let (dst, st2) := st1b.allocFreshFVar decl.fvarId .objPtr
        let st2' := match decl.value with
          | .ctor info _ _ => st2.setActiveCtor dst info.name
          | _ => st2
        let (kCode, st3) ← lowerImpureStepPure fuel ctx st2' (.inl k)
        return (wrapEscapeBoxPure boxBinds
          (.letBind dst .objPtr (.allocCtor cidx argVars' scVars) kCode), st3)
      | _ =>
        let isBox := match decl.value with | .box _ _ _ => true | _ => false
        let ty := inferImpureRhsTypePure st1 rhs rawDeclTy isBox
        let (dst, st2) := st1.allocFreshFVar decl.fvarId ty
        let st2' := match decl.value with
          | .ctor info args _ =>
            if args.isEmpty && isBoxableNullaryCtor info.name && ctx.allowStage1DHeap && isHeapPtrType rawDeclTy then
              st2.setRawImm dst .i8
            else if lnirTypeEq ty .objPtr then
              st2.setActiveCtor dst info.name
            else st2
          | .fvar f _ =>
            match st.lookupFVar? f >>= st.getRawImm? with
            | some bty => st2.setRawImm dst bty
            | none => st2
          | _ =>
            if ctx.allowStage1DHeap then
              match decl.value with
              | .erased => st2.setRawImm dst .i8
              | .box _ x _ =>
                match st.lookupFVar? x with
                | some srcVid =>
                  let svt := st.getVarType srcVid
                  if (isUnboxedScalarOrTuple svt || lnirTypeEq svt .f32) && boxScalarClassOk ctx.arch svt then
                    st2.setRawImm dst svt
                  else st2
                | none => st2
              | _ => st2
            else st2
        match rhs with
        | .isExclusive _ =>
          let (exclVar, st3) := st2'.freshVar .i1
          let (kCode, st4) ← lowerImpureStepPure fuel ctx st3 (.inl k)
          return (.letBind exclVar .i1 rhs (.letBind dst .i1 (.scalar (.unaryOp .not (.var exclVar))) kCode), st4)
        | _ =>
          let (kCode, st3) ← lowerImpureStepPure fuel ctx st2' (.inl k)
          return (.letBind dst ty rhs kCode, st3) : Except String (LNIRCode × RealBridgeState)) = .ok (code, st'))
    (h_eval : evalStepF Δ (fuel + 1) ctx lenv hst (.inl (.let decl k)) = .ok (v, hst')) :
    evalCodeF Φ (fuel + 1) venv hst code = .ok (v, hst') := by
  rw [evalStepF.eq_def] at h_eval
  simp only at h_eval
  -- the fragment-refusal gate: discharged by `hfrag` (the caller names the live shape)
  simp only [hfrag, Bool.false_eq_true, reduceIte] at h_eval
  -- the dependent callTarget? matcher: refute the some-branch with `hnc_src`
  split at h_eval
  · rename_i heq
    rw [hnc_src] at heq
    exact nomatch heq
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower
  let rawDeclTy := lowerGroundImpureTypeWith ctx decl.type
  cases hl : lowerImpureLetValuePure ctx st decl.value rawDeclTy with
  | error _ => rw [hl] at h_lower; exact nomatch h_lower
  | ok pl =>
    rw [hl] at h_lower; rcases pl with ⟨rhs, st1⟩
    cases hev : evalLetValue ctx lenv hst decl.value rawDeclTy with
    | error _ => rw [hev] at h_eval; exact nomatch h_eval
    | ok pev =>
      rw [hev] at h_eval; rcases pev with ⟨val, hst1, ctor?⟩; dsimp only at h_eval h_lower
      have hst1Eq := lowerImpureLetValuePure_st_eq ctx st st1 decl.value rawDeclTy rhs hl
      subst st1
      rcases lowerImpureLetValuePure_sound ctx st lenv venv hst hst1 decl.value rawDeclTy rhs st val ctor?
          hnoScCtor hinv hl hev with ⟨_, hrhsEval, htyEq, hctorEq⟩
      let ty := inferImpureRhsTypePure st rhs rawDeclTy
        (match decl.value with | .box _ _ _ => true | _ => false)
      have hEvalK : evalStepF Δ fuel ctx
          (lenv.bind decl.fvarId val
            (match decl.value with | .ctor _ _ _ => if lnirTypeEq ty .objPtr then ctor? else none | _ => none)
            (some ty))
          hst1 (.inl k) = .ok (v, hst') := by
        have htyEq' : ty = _ := htyEq
        have hEqEnv :
            lenv.bind decl.fvarId val
              (match decl.value with
               | .ctor _ _ _ => if lnirTypeEq ty .objPtr then ctor? else none
               | _ => none)
              (some ty) = _ :=
          congrArg (fun t =>
            lenv.bind decl.fvarId val
              (match decl.value with
               | .ctor _ _ _ => if lnirTypeEq t .objPtr then ctor? else none
               | _ => none)
              (some t)) htyEq'
        rw [hEqEnv]; exact h_eval
      split at h_lower
      · rename_i cidx argVars scVars
        have hnotBox : (match decl.value with | .box _ _ _ => true | _ => false) = false := by
          cases hdv : decl.value <;> try rfl
          rw [hdv] at hl; unfold lowerImpureLetValuePure at hl
          dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe] at hl
          cases hlu : st.lookupBoundFVar _ <;> rw [hlu] at hl
          · exact nomatch hl
          · dsimp only at hl
            split at hl <;>
              (split at hl <;>
                first | exact nomatch hl | (injection hl with hp; cases (Prod.mk.inj hp).1))
        have htyObj : ty = .objPtr := by
          dsimp only [ty]; rw [hnotBox]; rfl
        have hAllocSpec : (∀ u ∈ argVars, u < st.nextVarId) ∧ scVars = [] := by
          have hl' : lowerImpureLetValuePure ctx st decl.value rawDeclTy = .ok (.allocCtor cidx argVars scVars, st) := hl
          have hCtorAux : ∀ (info : Lean.Compiler.LCNF.CtorInfo) (args : Array (Lean.Compiler.LCNF.Arg .impure)),
              lowerRealCtor ctx st info.name info.cidx args.toList rawDeclTy = .ok (.allocCtor cidx argVars scVars, st) →
              (∀ u ∈ argVars, u < st.nextVarId) ∧ scVars = [] := by
            intro info args hc
            unfold lowerRealCtor at hc
            dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe] at hc
            cases hemp : args.toList.isEmpty <;> simp only [hemp, ↓reduceIte, Bool.false_eq_true] at hc
            · cases hall : ctx.allowStage1DHeap <;> simp only [hall, ↓reduceIte, Bool.false_eq_true] at hc
              · split at hc
                · split at hc
                  · exact nomatch hc
                  · split at hc
                    · exact nomatch hc
                    · injection hc with hp; cases (Prod.mk.inj hp).1
                · exact nomatch hc
              · cases hlay : ctx.findLayout? info.name <;> rw [hlay] at hc <;> dsimp only at hc
                · split at hc
                  · split at hc
                    · exact nomatch hc
                    · split at hc
                      · exact nomatch hc
                      · injection hc with hp; cases (Prod.mk.inj hp).1
                  · exact nomatch hc
                · split at hc
                  · exact nomatch hc
                  · cases hargL : lowerRealArgList ctx st true
                        (args.toList.drop (if args.toList.length > _ then args.toList.length - _ else 0)) with
                    | error _ => rw [hargL] at hc; exact nomatch hc
                    | ok pa =>
                      rw [hargL] at hc; dsimp only at hc
                      split at hc
                      · injection hc with hp
                        have hEq := LNIRExpr.allocCtor.inj (Prod.mk.inj hp).1
                        exact ⟨by rw [← hEq.2.1]; exact lowerRealArgList_lt ctx true _ st pa.2 lenv venv pa.1 hinv hargL,
                               hEq.2.2.symm⟩
                      · split at hc
                        · split at hc
                          · exact nomatch hc
                          · split at hc
                            · exact nomatch hc
                            · injection hc with hp; cases (Prod.mk.inj hp).1
                        · exact nomatch hc
            · repeat (first | contradiction | (split at hc) | (injection hc with hp; exact nomatch (Prod.mk.inj hp).1))
          cases hdv : decl.value with
          | ctor info args hh =>
            rw [hdv] at hl'; exact hCtorAux info args hl'
          | reuse slot info upd args hh =>
            rw [hdv] at hl'; dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind] at hl'
            cases hlu : st.lookupBoundFVar slot <;> rw [hlu] at hl'
            · exact nomatch hl'
            · dsimp only at hl'; split at hl'
              · exact hCtorAux info args hl'
              · exact nomatch hl'
          | lit l =>
            rw [hdv] at hl'; dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind, Pure.pure, Except.pure] at hl'
            cases hl0 : lowerLitValuePure l rawDeclTy ctx.arch true <;> rw [hl0] at hl'
            · exact nomatch hl'
            · injection hl' with hp
              exact absurd (hl0.trans (congrArg Except.ok (Prod.mk.inj hp).1))
                (lowerLitValuePure_not_allocCtor l rawDeclTy ctx.arch true cidx argVars scVars)
          | erased => rw [hdv] at hl'; injection hl' with hp; cases (Prod.mk.inj hp).1
          | fvar _ _ =>
            rw [hdv] at hl'
            dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind, Pure.pure, Except.pure,
              MonadExcept.throw, MonadExceptOf.throw, throwThe] at hl'
            split at hl'
            · exact nomatch hl'
            · cases hlu : st.lookupBoundFVar _ <;> rw [hlu] at hl'
              · exact nomatch hl'
              · injection hl' with hp; cases (Prod.mk.inj hp).1
          | oproj _ _ _ =>
            rw [hdv] at hl'
            dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind, Pure.pure, Except.pure,
              MonadExcept.throw, MonadExceptOf.throw, throwThe] at hl'
            cases hlu : st.lookupBoundFVar _ <;> rw [hlu] at hl'
            · exact nomatch hl'
            · dsimp only at hl'; split at hl' <;> try exact nomatch hl'
              all_goals (injection hl' with hp; cases (Prod.mk.inj hp).1)
          | uproj _ _ _ =>
            rw [hdv] at hl'
            dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind, Pure.pure, Except.pure,
              MonadExcept.throw, MonadExceptOf.throw, throwThe] at hl'
            cases hlu : st.lookupBoundFVar _ <;> rw [hlu] at hl'
            · exact nomatch hl'
            · dsimp only at hl'; split at hl'
              · injection hl' with hp; cases (Prod.mk.inj hp).1
              · split at hl'
                · exact nomatch hl'
                · cases h1 : st.resolveHeapCtor? ctx _ _ <;> rw [h1] at hl'
                  · exact nomatch hl'
                  · dsimp only at hl'; cases h2 : ctx.findLayout? _ <;> rw [h2] at hl'
                    · exact nomatch hl'
                    · dsimp only at hl'; cases h3 : RcCtorLayoutSpec.usizeSlot? _ _ <;> rw [h3] at hl'
                      · exact nomatch hl'
                      · injection hl' with hp; cases (Prod.mk.inj hp).1
          | sproj _ _ _ _ =>
            rw [hdv] at hl'
            dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind, Pure.pure, Except.pure,
              MonadExcept.throw, MonadExceptOf.throw, throwThe] at hl'
            cases hlu : st.lookupBoundFVar _ <;> rw [hlu] at hl'
            · exact nomatch hl'
            · dsimp only at hl'; split at hl'
              · injection hl' with hp; cases (Prod.mk.inj hp).1
              · split at hl'
                · exact nomatch hl'
                · cases h1 : st.resolveHeapCtor? ctx _ _ <;> rw [h1] at hl'
                  · exact nomatch hl'
                  · dsimp only at hl'; cases h2 : ctx.findLayout? _ <;> rw [h2] at hl'
                    · exact nomatch hl'
                    · dsimp only at hl'; cases h3 : RcCtorLayoutSpec.scalarSlot? _ _ _ <;> rw [h3] at hl'
                      · exact nomatch hl'
                      · dsimp only at hl'; split at hl'
                        · exact nomatch hl'
                        · injection hl' with hp; cases (Prod.mk.inj hp).1
          | fap fn args _ =>
            rw [hdv] at hl'
            dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind, Pure.pure, Except.pure,
              MonadExcept.throw, MonadExceptOf.throw, throwThe] at hl'
            cases hsl : lowerSliceCallPure? st fn args.toList rawDeclTy (ctx.findLocalCallee? fn).isSome ctx.arch
            · rw [hsl] at hl'; dsimp only at hl'
              cases ha : lowerRealArgList ctx st false args.toList <;> rw [ha] at hl'
              · exact nomatch hl'
              · dsimp only at hl'
                cases hi : lowerCanonicalIntrinsicPure? fn _ rawDeclTy _ _ ctx.arch ctx.gfSimdIntrinsics <;> rw [hi] at hl'
                · exact nomatch hl'
                · injection hl' with hp
                  exfalso
                  have hci := lowerCanonicalIntrinsicPure_sound ctx st lenv venv hst hst1 fn args
                    _ _ _ rawDeclTy _ val ctor? hinv ha hi (by rw [hdv] at hev; exact hev)
                  rcases hci with ⟨_, _, _, _, se, hse, _⟩
                  rw [(Prod.mk.inj hp).1] at hse; exact nomatch hse
            · rw [hsl] at hl'; injection hl' with hp
              exfalso
              have hslS := lowerSliceCallPure_sound ctx st lenv venv hst hst1 fn args
                _ rawDeclTy _ val ctor? hinv hsl (by rw [hdv] at hev; exact hev)
              rcases hslS with ⟨_, _, _, hdisj⟩
              rcases hdisj with ⟨_, he⟩ | ⟨_, _, _, he⟩ <;> (rw [(Prod.mk.inj hp).1] at he; exact nomatch he)
          | pap _ _ _ => rw [hdv] at hl'; exact nomatch hl'
          | box _ _ _ =>
            rw [hdv] at hl'
            dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind, Pure.pure, Except.pure,
              MonadExcept.throw, MonadExceptOf.throw, throwThe] at hl'
            cases hlu : st.lookupBoundFVar _ <;> rw [hlu] at hl'
            · exact nomatch hl'
            · dsimp only at hl'
              split at hl' <;>
                (split at hl' <;>
                  first | exact nomatch hl' | (injection hl' with hp; cases (Prod.mk.inj hp).1))
          | unbox _ _ =>
            rw [hdv] at hl'
            dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind, Pure.pure, Except.pure,
              MonadExcept.throw, MonadExceptOf.throw, throwThe] at hl'
            cases hlu : st.lookupBoundFVar _ <;> rw [hlu] at hl'
            · exact nomatch hl'
            · dsimp only at hl'
              split at hl' <;>
                (split at hl' <;>
                  first | exact nomatch hl' | (injection hl' with hp; cases (Prod.mk.inj hp).1))
          | isShared _ _ =>
            rw [hdv] at hl'
            dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind, Pure.pure, Except.pure,
              MonadExcept.throw, MonadExceptOf.throw, throwThe] at hl'
            cases hlu : st.lookupBoundFVar _ <;> rw [hlu] at hl'
            · exact nomatch hl'
            · dsimp only at hl'; split at hl'
              · injection hl' with hp; cases (Prod.mk.inj hp).1
              · split at hl'
                · injection hl' with hp; cases (Prod.mk.inj hp).1
                · exact nomatch hl'
          | reset _ _ _ =>
            rw [hdv] at hl'
            dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind, Pure.pure, Except.pure,
              MonadExcept.throw, MonadExceptOf.throw, throwThe] at hl'
            cases hlu : st.lookupBoundFVar _ <;> rw [hlu] at hl'
            · exact nomatch hl'
            · dsimp only at hl'; split at hl'
              · injection hl' with hp; cases (Prod.mk.inj hp).1
              · exact nomatch hl'
          | proj _ _ _ h | const _ _ _ h => cases h
        rcases hAllocSpec with ⟨hargLt, hscNil⟩
        subst hscNil
        dsimp only [evalExpr] at hrhsEval
        cases hvl : evalVarList venv argVars with
        | error _ => rw [hvl] at hrhsEval; exact nomatch hrhsEval
        | ok objs =>
          rw [hvl] at hrhsEval
          cases heb : escapeBoxListPure ctx st argVars with
          | error _ => rw [heb] at h_lower; exact nomatch h_lower
          | ok peb =>
            rw [heb] at h_lower; rcases peb with ⟨argVars', boxBinds, st1b⟩; dsimp only at h_lower
            rcases wrapEscapeBox_soundF Φ ctx fuel hst argVars st st1b lenv venv argVars' boxBinds objs
                hinv hargLt hvl heb with
              ⟨venv1b, hinv1b, -, -, hvl1b, hwrapBox⟩
            let dst := (st1b.allocFreshFVar decl.fvarId .objPtr).1
            let st2 := (st1b.allocFreshFVar decl.fvarId .objPtr).2
            let st2' := match decl.value with
              | .ctor info _ _ => st2.setActiveCtor dst info.name
              | _ => st2
            let storedCtor := match decl.value with
              | .ctor _ _ _ => if lnirTypeEq ty .objPtr then ctor? else none
              | _ => none
            have hinv2 : BridgeStateInv st2 (lenv.bind decl.fvarId val none (some .objPtr)) (venv1b.bind dst val) :=
              bridgeInv_bind_fresh st1b lenv venv1b decl.fvarId .objPtr val hinv1b
            have hinv2' : BridgeStateInv st2' (lenv.bind decl.fvarId val storedCtor (some ty)) (venv1b.bind dst val) := by
              dsimp only [st2', storedCtor]; rw [htyObj]
              cases hdv : decl.value with
              | ctor info args hh =>
                dsimp only
                have hct : ctor? = some info.name := by
                  apply hctorEq info args hh hdv
                  rfl
                rw [hct]; simp only [lnirTypeEq, lnirTypeEqFuel, ↓reduceIte]
                rw [← lenv_bind_withCtor]
                have hluDst : st2.lookupFVar? decl.fvarId = some dst := by
                  dsimp only [st2, dst]; rw [lookupFVar_allocFresh, beq_self_eq_true]; rfl
                exact bridgeInv_setActiveCtor st2 (lenv.bind decl.fvarId val none (some .objPtr))
                  (venv1b.bind dst val) dst info.name decl.fvarId hinv2 hluDst
              | _ => exact hinv2
            cases hk : lowerImpureStepPure fuel ctx st2' (.inl k) with
            | error _ => rw [hk] at h_lower; exact nomatch h_lower
            | ok pk =>
              rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
              have hkEval := evalCodeF_fuel_mono_step Φ fuel pk.1 (venv1b.bind dst val) hst1 v hst'
                (ih st2' pk.2 _ (venv1b.bind dst val) hst1 hst' v (.inl k) pk.1 hinv2' hfuncs hk hEvalK)
              have halloc1b : evalExpr venv1b hst (.allocCtor cidx argVars' []) = .ok (val, hst1) := by
                dsimp only [evalExpr]; rw [hvl1b]; exact hrhsEval
              rw [hwrapBox]
              rw [evalCodeF_letBind_evalExpr rfl]
              rw [halloc1b]; exact hkEval
      · rename_i hnotAllocCtor
        let st2 := (st.allocFreshFVar decl.fvarId ty).2
        let dst := (st.allocFreshFVar decl.fvarId ty).1
        have hinv2 : BridgeStateInv st2 (lenv.bind decl.fvarId val none (some ty)) (venv.bind dst val) :=
          bridgeInv_bind_fresh st lenv venv decl.fvarId ty val hinv
        let st2' := match decl.value with
          | .ctor info args _ =>
            if args.isEmpty && isBoxableNullaryCtor info.name && ctx.allowStage1DHeap && isHeapPtrType rawDeclTy then
              st2.setRawImm dst .i8
            else if lnirTypeEq ty .objPtr then
              st2.setActiveCtor dst info.name
            else st2
          | .fvar f _ =>
            match st.lookupFVar? f >>= st.getRawImm? with
            | some bty => st2.setRawImm dst bty
            | none => st2
          | _ =>
            if ctx.allowStage1DHeap then
              match decl.value with
              | .erased => st2.setRawImm dst .i8
              | .box _ x _ =>
                match st.lookupFVar? x with
                | some srcVid =>
                  let svt := st.getVarType srcVid
                  if (isUnboxedScalarOrTuple svt || lnirTypeEq svt .f32) && boxScalarClassOk ctx.arch svt then
                    st2.setRawImm dst svt
                  else st2
                | none => st2
              | _ => st2
            else st2
        let storedCtor := match decl.value with
          | .ctor _ _ _ => if lnirTypeEq ty .objPtr then ctor? else none
          | _ => none
        have hinv2' : BridgeStateInv st2' (lenv.bind decl.fvarId val storedCtor (some ty)) (venv.bind dst val) := by
          dsimp only [st2', storedCtor]
          cases hdv : decl.value with
          | ctor info args hh =>
            dsimp only
            cases hnull : (args.isEmpty && isBoxableNullaryCtor info.name && ctx.allowStage1DHeap && isHeapPtrType rawDeclTy)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hobj : lnirTypeEq ty .objPtr
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv2
              · simp only [↓reduceIte]
                have hct : ctor? = some info.name := by
                  apply hctorEq info args hh hdv
                  dsimp only [ty] at hobj; rw [hdv] at hobj; exact hobj
                rw [hct, ← lenv_bind_withCtor]
                have hluDst : st2.lookupFVar? decl.fvarId = some dst := by
                  dsimp only [st2, dst]; rw [lookupFVar_allocFresh, beq_self_eq_true]; rfl
                exact bridgeInv_setActiveCtor st2 (lenv.bind decl.fvarId val none (some ty))
                  (venv.bind dst val) dst info.name decl.fvarId hinv2 hluDst
            · simp only [↓reduceIte]
              have hargsEmp : args.isEmpty = true := by
                have h1 := (Bool.and_eq_true_iff.mp hnull).1
                have h2 := (Bool.and_eq_true_iff.mp h1).1
                exact (Bool.and_eq_true_iff.mp h2).1
              have hnotObj : lnirTypeEq ty .objPtr = false := by
                dsimp only [ty]; rw [hdv] at htyEq ⊢
                rw [htyEq]; dsimp only
                have hcNone : ctor? = none := by
                  rw [hdv] at hev hl
                  dsimp only [lowerImpureLetValuePure] at hl
                  dsimp only [evalLetValue] at hev
                  rw [hnoScCtor info args hh hdv] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev
                  have hempL : args.toList.isEmpty = true := by
                    cases args with | mk l => dsimp [Array.isEmpty, Array.size] at hargsEmp; cases l <;> simp_all
                  exact (lowerRealCtor_sound ctx st lenv venv info.name info.cidx args.toList
                    rawDeclTy rhs st val hst hst1 ctor? hinv hl hev).2.2.1 hempL |>.2
                rw [hcNone, Option.isSome, hargsEmp]; simp only [Bool.false_eq_true, ↓reduceIte]
                cases hraw : isUnboxedScalarOrTuple rawDeclTy
                · simp [lnirTypeEq, lnirTypeEqFuel]
                · have hhp := (Bool.and_eq_true_iff.mp hnull).2
                  rw [unboxed_not_heap rawDeclTy hraw] at hhp; exact nomatch hhp
              rw [hnotObj]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact bridgeInv_setRawImm st2 _ _ dst .i8 hinv2
          | fvar f _ =>
            dsimp only
            cases (st.lookupFVar? f >>= st.getRawImm?)
            · exact hinv2
            · exact bridgeInv_setRawImm st2 _ _ dst _ hinv2
          | erased =>
            dsimp only; split
            · exact bridgeInv_setRawImm st2 _ _ dst .i8 hinv2
            · exact hinv2
          | box _ x _ =>
            dsimp only; split
            · cases st.lookupFVar? x
              · exact hinv2
              · dsimp only; split
                · exact bridgeInv_setRawImm st2 _ _ dst _ hinv2
                · exact hinv2
            · exact hinv2
          | _ =>
            dsimp only; split <;> exact hinv2
        have hst2Next : st2'.nextVarId = st.nextVarId + 1 := by
          dsimp only [st2']
          cases decl.value with
          | ctor _ _ _ =>
            dsimp only
            split <;> first | rfl | (split <;> rfl)
          | fvar f _ => dsimp only; cases (st.lookupFVar? f >>= st.getRawImm?) <;> rfl
          | erased => dsimp only; split <;> rfl
          | box _ x _ =>
            dsimp only; split
            · cases st.lookupFVar? x
              · rfl
              · dsimp only; split <;> rfl
            · rfl
          | _ => dsimp only; split <;> rfl
        clear hl htyEq hctorEq
        split at h_lower
        · rename_i objVar
          dsimp only at h_lower hrhsEval
          rcases hrhsEval with ⟨b, hexclEval, rfl⟩
          split at h_lower
          · exact nomatch h_lower
          · rename_i pk hk
            injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hcodeEq, _⟩
            have hkClean : lowerImpureStepPure fuel ctx (st2'.freshVar .i1).2 (.inl k) = .ok pk := hk
            have hexclId : (st2'.freshVar .i1).1 = st2'.nextVarId := (freshVar_spec st2' .i1).1
            have hne : st2'.nextVarId ≠ dst := by
              change st2'.nextVarId ≠ st.nextVarId
              rw [hst2Next]; exact Nat.ne_of_gt (Nat.lt_succ_self _)
            have hinv3 : BridgeStateInv (st2'.freshVar .i1).2
                (lenv.bind decl.fvarId (.bool (!b)) storedCtor (some ty))
                ((venv.bind (st2'.freshVar .i1).1 (.bool b)).bind dst (.bool (!b))) := by
              rw [hexclId, varEnv_bind_comm venv st2'.nextVarId dst (.bool b) (.bool (!b)) hne, ← hexclId]
              exact bridgeInv_freshVar st2' _ (venv.bind dst (.bool (!b))) .i1 (.bool b) hinv2'
            have hkEval := evalCodeF_fuel_mono_step Φ fuel pk.1 _ hst1 v hst'
              (ih (st2'.freshVar .i1).2 pk.2 _ _ hst1 hst' v (.inl k) pk.1 hinv3 hfuncs hkClean hEvalK)
            rw [← hcodeEq]
            rw [evalCodeF_letBind_evalExpr rfl]
            rw [hexclEval]
            simp only []
            rw [evalCodeF_letBind_evalExpr rfl]
            dsimp only [evalExpr, evalScalarExpr]
            rw [VarEnv.bind_self]; dsimp only [evalUnaryOp]
            exact hkEval
        · rename_i hnotExcl
          have hrhsEval' : evalExpr venv hst rhs = .ok (val, hst1) := by
            cases hr : rhs <;> rw [hr] at hrhsEval hnotExcl
            case isExclusive u => exact absurd rfl (hnotExcl u)
            all_goals exact hrhsEval
          split at h_lower
          · exact nomatch h_lower
          · rename_i pk hk
            injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hcodeEq, _⟩
            have hkClean : lowerImpureStepPure fuel ctx st2' (.inl k) = .ok pk := hk
            have hkEval := evalCodeF_fuel_mono_step Φ fuel pk.1 (venv.bind dst val) hst1 v hst'
              (ih st2' pk.2 _ (venv.bind dst val) hst1 hst' v (.inl k) pk.1 hinv2' hfuncs hkClean hEvalK)
            rw [← hcodeEq]
            rw [evalCodeF_letBind_evalExpr (FuncEnv.callTarget?_of_evalExpr_ok hrhsEval')]
            rw [hrhsEval']
            exact hkEval

/-- Mirror of `lowerScalarSlotCtor_sound` (CtorScalarCall) with both environments. -/
theorem lowerScalarSlotCtor_soundF (Δ : DeclEnv) (Φ : FuncEnv) (fuel : Nat) (ctx : RealBridgeCtx)
    (ih : ∀ (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
      (target : Lean.Compiler.LCNF.Code .impure ⊕
        (VarId × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure)))
      (code : LNIRCode),
      BridgeStateInv st lenv venv →
      (∀ f, lenv.funcs f = none) →
      lowerImpureStepPure fuel ctx st target = .ok (code, st') →
      (match target with
       | .inl c => evalStepF Δ fuel ctx lenv hst (.inl c) = .ok (v, hst')
       | .inr (condVar, isBool, idx, discr?, alts) =>
         condVar < st.nextVarId ∧
         (∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) ∧
         (lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true) ∧
         ∃ cond, venv condVar = some cond ∧
           evalStepF Δ fuel ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) →
      evalCodeF Φ fuel venv hst code = .ok (v, hst'))
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (fvarId : Lean.FVarId) (binderName : Lean.Name) (declTy : Lean.Expr)
    (info : Lean.Compiler.LCNF.CtorInfo) (args : Array (Lean.Compiler.LCNF.Arg .impure))
    (himp : Lean.Compiler.LCNF.Purity.impure = .impure)
    (k : Lean.Compiler.LCNF.Code .impure) (code : LNIRCode)
    (hinv : BridgeStateInv st lenv venv)
    (hfuncs : ∀ f, lenv.funcs f = none)
    (hsc : (ctx.allowStage1DHeap && (info.usize > 0 || info.ssize > 0)) = true)
    (h_lower : (do
      let some spec := ctx.findLayout? info.name
        | throw s!"[lean-native] Unknown constructor layout `{info.name}`"
      if args.size != spec.objSlots then
        throw s!"[lean-native] Ctor `{info.name}` expected {spec.objSlots} object args, got {args.size}"
      let (objVars, st1) ← lowerRealArgList ctx st true args.toList
      let (objVars', boxBinds, st1b) ← escapeBoxListPure ctx st1 objVars
      let objTys := objVars'.map st1b.getVarType
      if !(objTys.all fun t => isSupportedStage1BScalarOrTuple t ctx.arch || isHeapPtrType t) then
        throw s!"[lean-native] Unsupported object field type in `{info.name}`"
      let (zeros, stZ) := allocZeroScalarSlotsPure st1b spec.scalarSlots
      let (dst, st2) := stZ.allocFreshFVar fvarId .objPtr
      let st2' := st2.setActiveCtor dst info.name
      let (kCode, st3) ← lowerImpureStepPure fuel ctx st2' (.inl k)
      return (wrapEscapeBoxPure boxBinds (wrapZeroScalarSlotsPure zeros
        (.letBind dst .objPtr (.allocCtor spec.cidx objVars' (zeros.map Prod.fst)) kCode)), st3) :
        Except String (LNIRCode × RealBridgeState)) = .ok (code, st'))
    (h_eval : evalStepF Δ (fuel + 1) ctx lenv hst
      (.inl (.let { fvarId := fvarId, binderName := binderName, type := declTy,
                    value := .ctor info args himp } k)) = .ok (v, hst')) :
    evalCodeF Φ (fuel + 1) venv hst code = .ok (v, hst') := by
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    MonadExcept.throw, MonadExceptOf.throw, throwThe] at h_lower
  rw [evalStepF.eq_def] at h_eval
  simp only at h_eval
  simp only [show outsideCallFragment ctx (lowerGroundImpureTypeWith ctx declTy)
    (.ctor info args himp) = false from rfl, Bool.false_eq_true, reduceIte] at h_eval
  split at h_eval
  · rename_i heq
    rw [show LeanNative.IR.RealLCNFCallSemantics.DeclEnv.callTarget? Δ ctx
        (.ctor info args himp) = none from rfl] at heq
    exact nomatch heq
  dsimp only [evalLetValue] at h_eval
  rw [hsc] at h_eval; simp only [↓reduceIte] at h_eval
  cases hlay : ctx.findLayout? info.name <;> rw [hlay] at h_lower h_eval
  · exact nomatch h_lower
  · rename_i spec; dsimp only at h_lower h_eval
    cases har : (args.size != spec.objSlots) <;>
      simp only [har, ↓reduceIte, Bool.false_eq_true] at h_lower h_eval
    · cases hargL : lowerRealArgList ctx st true args.toList with
      | error _ => rw [hargL] at h_lower; exact nomatch h_lower
      | ok pa =>
        rw [hargL] at h_lower; rcases pa with ⟨objVars, st1⟩; dsimp only at h_lower
        rcases lowerRealArgList_sound ctx st lenv venv true args.toList objVars st1 hinv hargL with
          ⟨vs, hevalArgs, hvarList, _, hst1Eq, _⟩
        have hltVars := lowerRealArgList_lt ctx true args.toList st st1 lenv venv objVars hinv hargL
        subst st1
        rw [hevalArgs] at h_eval; dsimp only at h_eval
        cases heb : escapeBoxListPure ctx st objVars with
        | error _ => rw [heb] at h_lower; exact nomatch h_lower
        | ok peb =>
          rw [heb] at h_lower; rcases peb with ⟨objVars', boxBinds, st1b⟩; dsimp only at h_lower
          rcases wrapEscapeBox_soundF Φ ctx fuel hst objVars st st1b lenv venv objVars' boxBinds vs
              hinv hltVars hvarList heb with
            ⟨venv1b, hinv1b, -, hlt1b, hvarList1b, hwrapBox⟩
          cases htyOk : (!(objVars'.map st1b.getVarType).all
              (fun t => isSupportedStage1BScalarOrTuple t ctx.arch || isHeapPtrType t)) <;>
            simp only [htyOk, ↓reduceIte, Bool.false_eq_true] at h_lower
          · rcases allocZeroScalarSlotsPure_relF Φ spec.scalarSlots st1b lenv venv1b fuel hst hinv1b with
              ⟨venvZ, hinvZ, hagreeZ, hvlZeros, hwrapZ⟩
            let zeros := (allocZeroScalarSlotsPure st1b spec.scalarSlots).1
            let stZ := (allocZeroScalarSlotsPure st1b spec.scalarSlots).2
            let dst := (stZ.allocFreshFVar fvarId .objPtr).1
            let st2 := (stZ.allocFreshFVar fvarId .objPtr).2
            let st2' := st2.setActiveCtor dst info.name
            have hdstEq : dst = stZ.nextVarId := rfl
            have hluDst : st2.lookupFVar? fvarId = some dst := by
              dsimp only [st2, dst]; rw [lookupFVar_allocFresh, beq_self_eq_true]; rfl
            have hobjZ : evalVarList venvZ objVars' = .ok vs :=
              (evalVarList_venv_agree objVars' venv1b venvZ st1b.nextVarId hlt1b hagreeZ).trans hvarList1b
            cases hk : lowerImpureStepPure fuel ctx st2' (.inl k) with
            | error _ => rw [hk] at h_lower; exact nomatch h_lower
            | ok pk =>
              rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
              rw [hwrapBox, hwrapZ]
              let zvals := spec.scalarSlots.map fun _ => Val.u64 0
              cases hempty : (vs.isEmpty && zvals.isEmpty)
              · dsimp only [zvals] at hempty
                rw [hempty] at h_eval; simp only [Bool.false_eq_true, ↓reduceIte] at h_eval
                cases hwf : (!vs.all Val.wfField)
                · rw [hwf] at h_eval; simp only [Bool.false_eq_true, ↓reduceIte] at h_eval
                  let allocRes := hst.allocHeapCtor spec.cidx vs zvals
                  have hallocEval : evalExpr venvZ hst
                      (.allocCtor spec.cidx objVars' (zeros.map Prod.fst)) =
                      .ok (.objPtr allocRes.1, allocRes.2) := by
                    dsimp only [evalExpr]; rw [hobjZ, hvlZeros]
                    change (if (vs.isEmpty && zvals.isEmpty) then _ else _) = _
                    rw [hempty, hwf]; rfl
                  have hinv2 : BridgeStateInv st2
                      (lenv.bind fvarId (.objPtr allocRes.1) none (some .objPtr))
                      (venvZ.bind dst (.objPtr allocRes.1)) :=
                    bridgeInv_bind_fresh stZ lenv venvZ fvarId .objPtr (.objPtr allocRes.1) hinvZ
                  have hinv2' : BridgeStateInv st2'
                      (lenv.bind fvarId (.objPtr allocRes.1) (some info.name) (some .objPtr))
                      (venvZ.bind dst (.objPtr allocRes.1)) := by
                    rw [← lenv_bind_withCtor]
                    exact bridgeInv_setActiveCtor st2 _ _ dst info.name fvarId hinv2 hluDst
                  have hEvalK : evalStepF Δ fuel ctx
                      (lenv.bind fvarId (.objPtr allocRes.1) (some info.name) (some .objPtr))
                      allocRes.2 (.inl k) = .ok (v, hst') := h_eval
                  have hkEval := evalCodeF_fuel_mono_step Φ fuel pk.1 _ allocRes.2 v hst'
                    (ih st2' pk.2 _ _ allocRes.2 hst' v (.inl k) pk.1 hinv2' hfuncs hk hEvalK)
                  rw [evalCodeF_letBind_evalExpr rfl]
                  rw [hallocEval]
                  exact hkEval
                · rw [hwf] at h_eval; simp only [↓reduceIte] at h_eval; exact nomatch h_eval
              · dsimp only [zvals] at hempty
                rw [hempty] at h_eval; simp only [↓reduceIte] at h_eval
                let tupVal : Val := .tuple [.u64 spec.cidx.toUInt64]
                have hallocEval : evalExpr venvZ hst
                    (.allocCtor spec.cidx objVars' (zeros.map Prod.fst)) = .ok (tupVal, hst) := by
                  dsimp only [evalExpr]; rw [hobjZ, hvlZeros]
                  change (if (vs.isEmpty && zvals.isEmpty) then _ else _) = _
                  rw [hempty]; rfl
                have hinv2 : BridgeStateInv st2
                    (lenv.bind fvarId tupVal none (some .objPtr))
                    (venvZ.bind dst tupVal) :=
                  bridgeInv_bind_fresh stZ lenv venvZ fvarId .objPtr tupVal hinvZ
                have hinv2' : BridgeStateInv st2'
                    (lenv.bind fvarId tupVal (some info.name) (some .objPtr))
                    (venvZ.bind dst tupVal) := by
                  rw [← lenv_bind_withCtor]
                  exact bridgeInv_setActiveCtor st2 _ _ dst info.name fvarId hinv2 hluDst
                have hEvalK : evalStepF Δ fuel ctx
                    (lenv.bind fvarId tupVal (some info.name) (some .objPtr))
                    hst (.inl k) = .ok (v, hst') := h_eval
                have hkEval := evalCodeF_fuel_mono_step Φ fuel pk.1 _ hst v hst'
                  (ih st2' pk.2 _ _ hst hst' v (.inl k) pk.1 hinv2' hfuncs hk hEvalK)
                rw [evalCodeF_letBind_evalExpr rfl]
                rw [hallocEval]
                exact hkEval
          · exact nomatch h_lower
    · exact nomatch h_lower

/-- Mirror of `lowerLetStep_sound` (CtorScalarCall), parameterized over the call rule:
    `hcall` carries the WHOLE obligation of the resolved-local-call arm (the one arm L1's
    semantics deliberately errors on), so this lemma stays mechanical and its caller
    supplies the alignment machinery (per the header, a sibling rung re-proves this
    SHAPE with its own evaluators rather than instantiating it). `proj`/`const` are
    impossible at `.impure`; of the remaining non-`ctor`/`fap` value constructors, the
    gate-refused shapes (`lit`, `fvar`, `pap`) close against the evaluator's refusal,
    and the rest share one `all_goals` closer — each supplies its own source-side
    callTarget? miss and not-a-scalar-ctor witness, elaborated per goal
    (`by rfl` / `by cases h`). -/
theorem lowerLetStep_soundF (Δ : DeclEnv) (Φ : FuncEnv)
    (fuel : Nat) (ctx : RealBridgeCtx)
    (ih : ∀ (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
      (target : Lean.Compiler.LCNF.Code .impure ⊕
        (VarId × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure)))
      (code : LNIRCode),
      BridgeStateInv st lenv venv →
      (∀ f, lenv.funcs f = none) →
      lowerImpureStepPure fuel ctx st target = .ok (code, st') →
      (match target with
       | .inl c => evalStepF Δ fuel ctx lenv hst (.inl c) = .ok (v, hst')
       | .inr (condVar, isBool, idx, discr?, alts) =>
         condVar < st.nextVarId ∧
         (∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) ∧
         (lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true) ∧
         ∃ cond, venv condVar = some cond ∧
           evalStepF Δ fuel ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) →
      evalCodeF Φ fuel venv hst code = .ok (v, hst'))
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (decl : Lean.Compiler.LCNF.LetDecl .impure) (k : Lean.Compiler.LCNF.Code .impure) (code : LNIRCode)
    (hinv : BridgeStateInv st lenv venv)
    (hfuncs : ∀ f, lenv.funcs f = none)
    (hcall : ∀ (fvarId : Lean.FVarId) (binderName : Lean.Name) (declTy : Lean.Expr)
      (fnName : Lean.Name) (argsA : Array (Lean.Compiler.LCNF.Arg .impure))
      (himp : Lean.Compiler.LCNF.Purity.impure = .impure) (sym : String),
      ctx.findLocalCallee? fnName = some sym →
      lowerLocalCallStep fuel ctx st fvarId declTy fnName argsA k sym = .ok (code, st') →
      evalStepF Δ (fuel + 1) ctx lenv hst
        (.inl (.let ⟨fvarId, binderName, declTy, .fap fnName argsA himp⟩ k)) = .ok (v, hst') →
      evalCodeF Φ (fuel + 1) venv hst code = .ok (v, hst'))
    (h_lower : lowerImpureStepPure (fuel + 1) ctx st (.inl (.let decl k)) = .ok (code, st'))
    (h_eval : evalStepF Δ (fuel + 1) ctx lenv hst (.inl (.let decl k)) = .ok (v, hst')) :
    evalCodeF Φ (fuel + 1) venv hst code = .ok (v, hst') := by
  dsimp only [lowerImpureStepPure] at h_lower
  rcases decl with ⟨fvarId, binderName, declTy, lv⟩
  cases hlv : lv
  case ctor info args himp =>
    subst hlv; dsimp only at h_lower
    cases hsc : (ctx.allowStage1DHeap && (info.usize > 0 || info.ssize > 0))
    · rw [hsc] at h_lower; simp only [Bool.false_eq_true, ↓reduceIte] at h_lower
      apply lowerLetNonScalarCtor_soundF Δ Φ fuel ctx ih st st' lenv venv hst hst' v
        ⟨fvarId, binderName, declTy, .ctor info args himp⟩ k code hinv hfuncs
        (fun _ _ _ h => by cases h; exact hsc) rfl rfl _ h_eval
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower ⊢
      cases hl : lowerImpureLetValuePure ctx st (.ctor info args himp) (lowerGroundImpureTypeWith ctx declTy)
      · rw [hl] at h_lower; exact nomatch h_lower
      · rename_i pl; rw [hl] at h_lower; dsimp only at h_lower ⊢
        have h_eval0 : evalStepF Δ (fuel + 1) ctx lenv hst
            (.inl (.let ⟨fvarId, binderName, declTy, .ctor info args himp⟩ k)) = .ok (v, hst') := h_eval
        rw [evalStepF.eq_def] at h_eval0
        simp only at h_eval0
        simp only [show outsideCallFragment ctx (lowerGroundImpureTypeWith ctx declTy)
          (.ctor info args himp) = false from rfl, Bool.false_eq_true, reduceIte] at h_eval0
        split at h_eval0
        · rename_i heq
          rw [show LeanNative.IR.RealLCNFCallSemantics.DeclEnv.callTarget? Δ ctx
              (.ctor info args himp) = none from rfl] at heq
          exact nomatch heq
        cases hev : evalLetValue ctx lenv hst (.ctor info args himp) (lowerGroundImpureTypeWith ctx declTy)
        · rw [hev] at h_eval0; exact nomatch h_eval0
        · rename_i pev
          have hnotEx : ∀ u, pl.1 ≠ .isExclusive u := by
            intro u hex
            dsimp only [lowerImpureLetValuePure] at hl
            dsimp only [evalLetValue] at hev
            rw [hsc] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev
            rcases lowerRealCtor_sound ctx st lenv venv info.name info.cidx args.toList
                (lowerGroundImpureTypeWith ctx declTy) pl.1 pl.2 pev.1 hst pev.2.1 pev.2.2 hinv hl hev with
              ⟨_, _, hempC, hneC⟩
            cases hb : args.toList.isEmpty
            · rcases hneC hb with ⟨_, he, _⟩ | ⟨_, _, _, _, he, _⟩ <;> (rw [hex] at he; exact nomatch he)
            · rcases hempC hb with ⟨⟨_, he, _⟩, _⟩; rw [hex] at he; exact nomatch he
          rcases pl with ⟨rhs, st1⟩; dsimp only at h_lower hnotEx ⊢
          cases hrhs : rhs
          all_goals (try exact False.elim (hnotEx _ hrhs))
          all_goals (rw [hrhs] at h_lower; exact h_lower)
    · rw [hsc] at h_lower; simp only [↓reduceIte] at h_lower
      exact lowerScalarSlotCtor_soundF Δ Φ fuel ctx ih st st' lenv venv hst hst' v
        fvarId binderName declTy info args himp k code hinv hfuncs hsc h_lower h_eval
  case fap fnName args himp =>
    subst hlv; dsimp only at h_lower
    cases hloc : ctx.findLocalCallee? fnName with
    | some sym =>
      rw [hloc] at h_lower; dsimp only at h_lower
      exact hcall fvarId binderName declTy fnName args himp sym hloc h_lower h_eval
    | none =>
      rw [hloc] at h_lower; dsimp only at h_lower
      have hnc_src : LeanNative.IR.RealLCNFCallSemantics.DeclEnv.callTarget? Δ ctx
          (.fap fnName args himp) = none := by
        simp only [LeanNative.IR.RealLCNFCallSemantics.DeclEnv.callTarget?]
        cases hl : LeanNative.IR.RealLCNFCallSemantics.DeclEnv.lookup? Δ fnName
        · rfl
        · rw [hloc]; rfl
      apply lowerLetNonScalarCtor_soundF Δ Φ fuel ctx ih st st' lenv venv hst hst' v
        ⟨fvarId, binderName, declTy, .fap fnName args himp⟩ k code hinv hfuncs
        (fun _ _ _ h => nomatch h) hnc_src rfl _ h_eval
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower ⊢
      cases hl : lowerImpureLetValuePure ctx st (.fap fnName args himp) (lowerGroundImpureTypeWith ctx declTy)
      · rw [hl] at h_lower; exact nomatch h_lower
      · rename_i pl; rw [hl] at h_lower; dsimp only at h_lower ⊢
        have h_eval0 : evalStepF Δ (fuel + 1) ctx lenv hst
            (.inl (.let ⟨fvarId, binderName, declTy, .fap fnName args himp⟩ k)) = .ok (v, hst') := h_eval
        rw [evalStepF.eq_def] at h_eval0
        simp only at h_eval0
        simp only [show outsideCallFragment ctx (lowerGroundImpureTypeWith ctx declTy)
          (.fap fnName args himp) = false from rfl, Bool.false_eq_true, reduceIte] at h_eval0
        split at h_eval0
        · rename_i heq
          rw [hnc_src] at heq
          exact nomatch heq
        cases hev : evalLetValue ctx lenv hst (.fap fnName args himp) (lowerGroundImpureTypeWith ctx declTy)
        · rw [hev] at h_eval0; exact nomatch h_eval0
        · rename_i pev
          have hnotExAlloc : (∀ u, pl.1 ≠ .isExclusive u) ∧ (∀ t os ss, pl.1 ≠ .allocCtor t os ss) := by
            have hl0 := hl
            dsimp only [lowerImpureLetValuePure, Bind.bind, Except.bind] at hl0
            cases hsl : lowerSliceCallPure? st fnName args.toList (lowerGroundImpureTypeWith ctx declTy)
                (ctx.findLocalCallee? fnName).isSome ctx.arch
            · rw [hsl] at hl0; dsimp only at hl0
              cases ha : lowerRealArgList ctx st false args.toList
              · rw [ha] at hl0; exact nomatch hl0
              · rename_i pa; rw [ha] at hl0; dsimp only at hl0
                cases hi : lowerCanonicalIntrinsicPure? fnName pa.1 (lowerGroundImpureTypeWith ctx declTy)
                    (pa.1.map pa.2.getVarType) (ctx.findLocalCallee? fnName).isSome ctx.arch ctx.gfSimdIntrinsics
                · rw [hi] at hl0; exact nomatch hl0
                · rename_i e0; rw [hi] at hl0
                  injection hl0 with hp; rcases Prod.mk.inj hp with ⟨he0, _⟩
                  rcases lowerCanonicalIntrinsicPure_sound ctx st lenv venv hst pev.2.1 fnName args himp
                      pa.1 pa.2 (lowerGroundImpureTypeWith ctx declTy) e0 pev.1 pev.2.2 hinv ha hi hev with
                    ⟨_, _, _, _, se, hse, _⟩
                  exact ⟨(fun u hex => by rw [he0, hex] at hse; exact nomatch hse),
                         (fun t os ss hae => by rw [he0, hae] at hse; exact nomatch hse)⟩
            · rename_i eSlice; rw [hsl] at hl0
              injection hl0 with hp; rcases Prod.mk.inj hp with ⟨heS, _⟩
              rcases lowerSliceCallPure_sound ctx st lenv venv hst pev.2.1 fnName args himp
                  (lowerGroundImpureTypeWith ctx declTy) eSlice pev.1 pev.2.2 hinv hsl hev with
                ⟨_, _, _, hdisj⟩
              rcases hdisj with ⟨_, hlen⟩ | ⟨_, _, _, hget⟩
              · exact ⟨(fun u hex => by rw [heS, hex] at hlen; exact nomatch hlen),
                       (fun t os ss hae => by rw [heS, hae] at hlen; exact nomatch hlen)⟩
              · exact ⟨(fun u hex => by rw [heS, hex] at hget; exact nomatch hget),
                       (fun t os ss hae => by rw [heS, hae] at hget; exact nomatch hget)⟩
          rcases pl with ⟨rhs, st1⟩; dsimp only at h_lower hnotExAlloc ⊢
          cases hrhs : rhs
          all_goals (try exact False.elim (hnotExAlloc.1 _ hrhs))
          all_goals (try exact False.elim (hnotExAlloc.2 _ _ _ hrhs))
          all_goals (rw [hrhs] at h_lower; simp only [ite_self]; exact h_lower)
  case proj a b c hpu => exact nomatch hpu
  case const a b c hpu => exact nomatch hpu
  -- The remaining value constructors share one closer: none is a scalar-slot
  -- constructor (`by cases h`), each misses the source-side `callTarget?` (`by rfl`),
  -- and the non-scalar-ctor mirror does the rest. Shapes with their own H3.2 emitters
  -- (string/big-`Nat` literals, closure applies, `pap`) are outside the fragment: the
  -- evaluator's refusal gate closes them HERE, which means the soundness statements say
  -- nothing about a run that reaches one (the coverage handoff keeps such declarations
  -- lowered-but-unproved); the live sub-shapes (small-`Nat` literal, closures off)
  -- reduce to the generic let-value path the mirror covers.
  case lit lv' =>
    subst hlv
    cases lv'
    case str s =>
      rw [evalStepF.eq_def] at h_eval
      simp only [outsideCallFragment, reduceIte] at h_eval
      exact nomatch h_eval
    case nat n =>
      cases hbig : isBigNatLit ctx.arch (lowerGroundImpureTypeWith ctx declTy) n
      case true =>
        rw [evalStepF.eq_def] at h_eval
        simp only [outsideCallFragment, hbig, reduceIte] at h_eval
        exact nomatch h_eval
      case false =>
        refine lowerLetNonScalarCtor_soundF Δ Φ fuel ctx ih st st' lenv venv hst hst' v
          ⟨fvarId, binderName, declTy, _⟩ k code hinv hfuncs
          (fun _ _ _ h => by cases h) (by rfl)
          (by simp only [outsideCallFragment, hbig]) ?_ h_eval
        have h_lower' := h_lower
        simp only [hbig, Bool.false_eq_true, reduceIte] at h_lower'
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower' ⊢
        cases hl : lowerImpureLetValuePure ctx st (.lit (.nat n)) (lowerGroundImpureTypeWith ctx declTy)
        · rw [hl] at h_lower'; exact nomatch h_lower'
        · rename_i pl; rw [hl] at h_lower'; dsimp only at h_lower' ⊢
          rcases pl with ⟨rhs, st1⟩
          have hnotAlloc : ∀ t os ss, rhs ≠ .allocCtor t os ss := by
            intro t os ss he; subst he; unfold lowerImpureLetValuePure at hl
            dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hl
            cases hl0 : lowerLitValuePure (.nat n) (lowerGroundImpureTypeWith ctx declTy) ctx.arch true <;> rw [hl0] at hl
            · exact nomatch hl
            · injection hl with hp
              exact lowerLitValuePure_not_allocCtor _ _ _ _ t os ss (hl0.trans (congrArg Except.ok (Prod.mk.inj hp).1))
          cases hrhs : rhs
          all_goals (try exact False.elim (hnotAlloc _ _ _ hrhs))
          all_goals (rw [hrhs] at h_lower'; simp only [ite_self]; exact h_lower')
    all_goals
      exact lowerLetNonScalarCtor_soundF Δ Φ fuel ctx ih st st' lenv venv hst hst' v
        ⟨fvarId, binderName, declTy, _⟩ k code hinv hfuncs
        (fun _ _ _ h => by cases h) (by rfl) (by rfl) h_lower h_eval
  case fvar x fargs =>
    subst hlv
    cases hclo : ctx.allowClosures && !fargs.isEmpty
    case true =>
      rw [evalStepF.eq_def] at h_eval
      simp only [outsideCallFragment, hclo, reduceIte] at h_eval
      exact nomatch h_eval
    case false =>
      refine lowerLetNonScalarCtor_soundF Δ Φ fuel ctx ih st st' lenv venv hst hst' v
        ⟨fvarId, binderName, declTy, _⟩ k code hinv hfuncs
        (fun _ _ _ h => by cases h) (by rfl)
        (by simp only [outsideCallFragment, hclo]) ?_ h_eval
      have h_lower' := h_lower
      simp only [hclo, Bool.false_eq_true, reduceIte] at h_lower'
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower' ⊢
      cases hl : lowerImpureLetValuePure ctx st (.fvar x fargs) (lowerGroundImpureTypeWith ctx declTy)
      · rw [hl] at h_lower'; exact nomatch h_lower'
      · rename_i pl; rw [hl] at h_lower'; dsimp only at h_lower' ⊢
        rcases pl with ⟨rhs, st1⟩
        have hnotAlloc : ∀ t os ss, rhs ≠ .allocCtor t os ss := by
          intro t os ss he; subst he; unfold lowerImpureLetValuePure at hl
          dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe] at hl
          split at hl
          · exact nomatch hl
          · cases hlu : st.lookupBoundFVar x <;> rw [hlu] at hl
            · exact nomatch hl
            · injection hl with hp; cases (Prod.mk.inj hp).1
        cases hrhs : rhs
        all_goals (try exact False.elim (hnotAlloc _ _ _ hrhs))
        all_goals (rw [hrhs] at h_lower'; exact h_lower')
  case pap pf pargs hpu =>
    subst hlv
    cases hclo : ctx.allowClosures
    case true =>
      rw [evalStepF.eq_def] at h_eval
      simp only [outsideCallFragment, hclo, reduceIte] at h_eval
      exact nomatch h_eval
    case false =>
      dsimp only at h_lower
      simp only [hclo, Bool.false_eq_true, reduceIte] at h_lower
      dsimp only [Bind.bind, Except.bind, lowerImpureLetValuePure] at h_lower
      exact nomatch h_lower
  all_goals
    (subst hlv
     exact lowerLetNonScalarCtor_soundF Δ Φ fuel ctx ih st st' lenv venv hst hst' v
       ⟨fvarId, binderName, declTy, _⟩ k code hinv hfuncs
       (fun _ _ _ h => by cases h) (by rfl) (by rfl) h_lower h_eval)

/-- Mirror of `bindJpCallArgsPure_rel` (JpTag) with the wrap conjunct at a fixed `Φ`:
    every wrapped binding is a `.scalar` expression, so the peel goes through the
    unfolding equation by `rfl`. Everything but the final conjunct is byte-for-byte L1. -/
theorem bindJpCallArgsPure_relF (Φ : FuncEnv) (ctx : RealBridgeCtx) (venv0 : VarEnv) (base : VarId)
    (ps : List (Lean.Compiler.LCNF.Param .impure)) (as_ : List (Lean.Compiler.LCNF.Arg .impure))
    (st0 st1 : RealBridgeState) (lenv : LEnv)
    (binds : List (Lean.FVarId × VarId × LNIRType × Option VarId))
    (hbase : base ≤ st0.nextVarId)
    (hfvarBase : ∀ y vid, st0.lookupFVar? y = some vid → vid < base)
    (hinv : BridgeStateInv st0 lenv venv0)
    (h : bindJpCallArgsPure ctx st0 ps as_ = .ok (binds, st1)) :
    ∃ vs, evalJpArgs lenv.vals as_ = .ok vs ∧
      st1.fvarMap = st0.fvarMap ∧ st1.activeCtor = st0.activeCtor ∧ st1.jpDecls = st0.jpDecls ∧
      st1.excluded = st0.excluded ∧
      st0.nextVarId ≤ st1.nextVarId ∧
      (∀ u, u < st0.nextVarId → st1.getVarType u = st0.getVarType u) ∧
      (∀ (st_m : RealBridgeState) (lenv_m : LEnv) (venv_m : VarEnv) (cur : VarId)
         (fuel : Nat) (hst : HeapState) (body : LNIRCode),
        BridgeStateInv st_m lenv_m venv_m →
        base ≤ cur → cur ≤ st0.nextVarId → st_m.nextVarId = st1.nextVarId →
        (∀ x vid, st_m.lookupFVar? x = some vid → vid < cur) →
        (∀ u, u < base → venv_m u = venv0 u) →
        ∃ lenv' venv',
          bindJpParams ctx lenv.tys lenv_m ps as_ vs = .ok lenv' ∧
          BridgeStateInv (applyJpParamMapPure st_m binds) lenv' venv' ∧
          evalCodeF Φ fuel venv_m hst (wrapJpCallBindsPure binds body) =
            evalCodeF Φ fuel venv' hst body) := by
  induction ps generalizing as_ st0 st1 binds with
  | nil =>
    cases as_ with
    | cons _ _ => exact nomatch h
    | nil =>
      injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      refine ⟨[], rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, ?_⟩
      intro st_m lenv_m venv_m _ _ _ _ hinv_m _ _ _ _ _
      exact ⟨lenv_m, venv_m, rfl, hinv_m, rfl⟩
  | cons p ps ih =>
    cases as_ with
    | nil => exact nomatch h
    | cons a as_ =>
      let rawPTy := lowerGroundImpureTypeWith ctx p.type
      have hArgOpt : ∃ (pTy : LNIRType) (argVid? : Option VarId) (v : Val)
          (rest : List (Lean.FVarId × VarId × LNIRType × Option VarId)),
          bindJpCallArgsPure ctx (st0.freshVar pTy).2 ps as_ = .ok (rest, st1) ∧
          binds = (p.fvarId, (st0.freshVar pTy).1, pTy, argVid?) :: rest ∧
          evalJpArg lenv.vals a = .ok v ∧
          pTy = jpParamType ctx lenv.tys p a ∧
          (∀ venv_m : VarEnv, (∀ u, u < base → venv_m u = venv0 u) →
            match argVid? with
            | some argVid => venv_m argVid = some v
            | none => v = .u64 0) := by
        cases a with
        | erased =>
          dsimp only [bindJpCallArgsPure, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          let pTy := if !ctx.allowStage1DHeap && isHeapPtrType rawPTy then .i64 else rawPTy
          cases hr : bindJpCallArgsPure ctx (st0.freshVar pTy).2 ps as_ with
          | error _ => rw [hr] at h; exact nomatch h
          | ok pr =>
            rw [hr] at h; injection h with hp
            rcases Prod.mk.inj hp with ⟨hb, hs⟩; subst hs
            exact ⟨pTy, none, .u64 0, pr.1, hr, hb.symm, rfl, rfl, fun _ _ => rfl⟩
        | type _ _ =>
          dsimp only [bindJpCallArgsPure, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          let pTy := if !ctx.allowStage1DHeap && isHeapPtrType rawPTy then .i64 else rawPTy
          cases hr : bindJpCallArgsPure ctx (st0.freshVar pTy).2 ps as_ with
          | error _ => rw [hr] at h; exact nomatch h
          | ok pr =>
            rw [hr] at h; injection h with hp
            rcases Prod.mk.inj hp with ⟨hb, hs⟩; subst hs
            exact ⟨pTy, none, .u64 0, pr.1, hr, hb.symm, rfl, rfl, fun _ _ => rfl⟩
        | fvar x =>
          dsimp only [bindJpCallArgsPure, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map] at h
          cases ha : lowerRealArg ctx st0 (.fvar x) true with
          | error _ => rw [ha] at h; exact nomatch h
          | ok pa =>
            rw [ha] at h; rcases pa with ⟨argVid, stA⟩
            rcases lowerRealArg_sound ctx st0 lenv venv0 (.fvar x) true argVid stA hinv ha with
              ⟨x', v, hxEq, hluX, hevalA, hvArg, htyX, hstA⟩
            injection hxEq with hx'; subst hx'
            subst stA; dsimp only at h
            let pTy :=
              if isUnboxedScalarOrTuple (st0.getVarType argVid) && isHeapPtrType rawPTy then
                st0.getVarType argVid
              else rawPTy
            cases hr : bindJpCallArgsPure ctx (st0.freshVar pTy).2 ps as_ with
            | error _ => rw [hr] at h; exact nomatch h
            | ok pr =>
              rw [hr] at h; injection h with hp
              rcases Prod.mk.inj hp with ⟨hb, hs⟩; subst hs
              refine ⟨pTy, some argVid, v, pr.1, hr, hb.symm, ?_, ?_, fun venv_m hvenvBase => ?_⟩
              · dsimp only [evalArg] at hevalA; dsimp only [evalJpArg]; exact hevalA
              · dsimp only [jpParamType, pTy, rawPTy]; rw [htyX]
              · exact (hvenvBase argVid (hfvarBase x argVid hluX)).trans hvArg
      rcases hArgOpt with ⟨pTy, argVid?, v, rest, hr, rfl, hevalA, hpTyEq, hvOpt⟩
      rcases freshVar_spec st0 pTy with ⟨hfv1, hfvNext, hfvTy, hfvLu, hfvCtor, _⟩
      let st2 := (st0.freshVar pTy).2
      have hbase2 : base ≤ st2.nextVarId := Nat.le_trans hbase (by rw [hfvNext]; exact Nat.le_succ _)
      have hfvarBase2 : ∀ y vid, st2.lookupFVar? y = some vid → vid < base := by
        intro y vid hy; rw [hfvLu] at hy; exact hfvarBase y vid hy
      have hinv2 : BridgeStateInv st2 lenv venv0 :=
        bridgeInv_ext st0 st2 lenv venv0 hinv (by rw [hfvNext]; exact Nat.le_succ _)
          (fun u hu => by rw [hfvTy u, nat_beq_false (Nat.ne_of_lt hu)]; rfl) rfl (fun u _ => hfvCtor u) rfl
      rcases ih as_ st2 st1 rest hbase2 hfvarBase2 hinv2 hr with
        ⟨vs, hevalRest, hfm, hac, hjp, hex, hnextR, htyR, hstepRest⟩
      refine ⟨v :: vs, by simp [evalJpArgs, hevalA, hevalRest], hfm, hac, hjp, hex,
        Nat.le_trans (by rw [hfvNext]; exact Nat.le_succ _) hnextR,
        fun u hu => by
          rw [htyR u (by rw [hfvNext]; exact Nat.lt_succ_of_lt hu), hfvTy u, nat_beq_false (Nat.ne_of_lt hu)]
          rfl,
        ?_⟩
      intro st_m lenv_m venv_m cur fuel hst body hinv_m hcurGe hcurLe hstmNext hstmLt hvenvBase
      let freshVid := (st0.freshVar pTy).1
      have hfreshEq : freshVid = st0.nextVarId := hfv1
      have hfreshLtStm : freshVid < st_m.nextVarId := by
        rw [hfreshEq, hstmNext]
        exact Nat.lt_of_lt_of_le (by rw [hfvNext]; exact Nat.lt_succ_self _) hnextR
      have hfreshGtStm : ∀ y vid, st_m.lookupFVar? y = some vid → vid < freshVid := by
        intro y vid hy; rw [hfreshEq]; exact Nat.lt_of_lt_of_le (hstmLt y vid hy) hcurLe
      let rawImm' := match argVid?.bind st_m.getRawImm? with
        | some bty => (freshVid, bty) :: st_m.rawImm.filter (fun (w, _) => w != freshVid)
        | none => st_m.rawImm.filter (fun (w, _) => w != freshVid)
      let st_m1 : RealBridgeState :=
        { (st_m.setVarType freshVid pTy) with
          fvarMap := (p.fvarId, freshVid) :: st_m.fvarMap.filter (fun (f, _) => f != p.fvarId)
          activeCtor := st_m.activeCtor.filter (fun (w, _) => w != freshVid)
          excluded := st_m.excluded.filter (fun (w, _) => w != freshVid)
          rawImm := rawImm' }
      let lenv_m1 := lenv_m.bind p.fvarId v none (some pTy)
      let venv_m1 := venv_m.bind freshVid v
      have hinv_m1 : BridgeStateInv st_m1 lenv_m1 venv_m1 :=
        bridgeInv_applyJpOne st_m lenv_m venv_m p.fvarId freshVid pTy v rawImm' hinv_m hfreshLtStm hfreshGtStm
      have hstm1Lt : ∀ y vid, st_m1.lookupFVar? y = some vid → vid < st2.nextVarId := by
        intro y vid hy
        have hlu1 := lookupFVar_cons st_m.fvarMap p.fvarId y freshVid
        change st_m1.lookupFVar? y = _ at hlu1; rw [hlu1] at hy
        cases hyp : (y == p.fvarId) <;> rw [hyp] at hy
        · simp only [Bool.false_eq_true, ↓reduceIte] at hy
          rw [hfvNext]; exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (hstmLt y vid hy) hcurLe)
        · simp only [↓reduceIte] at hy; injection hy with hvEq; rw [← hvEq, hfreshEq, hfvNext]
          exact Nat.lt_succ_self _
      have hvenv1Base : ∀ u, u < base → venv_m1 u = venv0 u := by
        intro u hu
        have huLtFresh : u < freshVid := by rw [hfreshEq]; exact Nat.lt_of_lt_of_le hu hbase
        exact (venv_bind_fresh venv_m freshVid u huLtFresh v).trans (hvenvBase u hu)
      rcases hstepRest st_m1 lenv_m1 venv_m1 st2.nextVarId fuel hst body
          hinv_m1 hbase2 (Nat.le_refl _) hstmNext hstm1Lt hvenv1Base with
        ⟨lenv', venv', hbindRest, hinvFinal, hevalWrap⟩
      have hbindHead : bindJpParams ctx lenv.tys lenv_m (p :: ps) (a :: as_) (v :: vs) = .ok lenv' := by
        dsimp only [bindJpParams]
        rw [← hpTyEq]
        exact hbindRest
      refine ⟨lenv', venv', hbindHead, hinvFinal, ?_⟩
      have hvM := hvOpt venv_m hvenvBase
      cases argVid? with
      | none =>
        subst hvM
        dsimp only [wrapJpCallBindsPure]
        rw [evalCodeF_letBind_evalExpr rfl]
        dsimp only [evalExpr, evalScalarExpr]
        exact hevalWrap
      | some argVid =>
        dsimp only [wrapJpCallBindsPure]
        rw [evalCodeF_letBind_evalExpr rfl]
        dsimp only [evalExpr, evalScalarExpr]
        rw [hvM]
        exact hevalWrap

end LeanNative.Proofs
