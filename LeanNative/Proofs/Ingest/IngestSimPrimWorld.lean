import LeanNative.Proofs.Ingest.IngestUnfoldSim
import LeanNative.Proofs.Ingest.IngestRelParams

/-!
# Track C (stream C2): world parameters at declaration entry

Ingest binds the `lcVoid` parameters *after* all parameters: `bindParams` returns the kept (non-world)
parameters and a `letLit v .unit .unit` prefix (`prefixUnits`), and `LNIR0` binds the kept parameters first
(`bindParamList`) and the world tokens last (`bindUnits`). `LCNFEval.bindL?` binds them interleaved, in
parameter order. The two orders agree because every `VarId` is fresh (`CtxWF`) and `VarAgree` only
reads a table entry's own `VarId`: `lookup_bindUnits` says the unit bindings are order-independent and
cannot shadow anything else.

`bpFold_agree_world` generalises `IngestUnfoldSim.bpFold_agree` to parameter lists with world tokens,
and `ingest_sound_SL_world` is `ingest_sound_SL` without the "no world parameters" hypothesis.

The one extra hypothesis, `WorldParamsVoid`, is a checked fragment predicate: a parameter that ingest
classifies as a world token (`.unit`) must be literally `lcVoid` for the LCNF semantics too (which binds `.unit`
only for `isVoidType`). The two differ only for ill-formed types such as `lcVoid α`, where ingest erases
the parameter but `bindL?` binds the argument: the smallest counterexample is a parameter of type
`.app (.const lcVoid []) a`.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-- `LNIR0`-side effect of the `letLit u .unit .unit` prefix on the environment. -/
def bindUnits (us : List VarId) (env : VarEnv) : VarEnv :=
  us.foldl (fun e u => e.bind u Val.unit) env

/-- The prefix ingest emits for world-token parameters. -/
def prefixUnits : List VarId → LNIR0.Code → LNIR0.Code
  | [], k => k
  | u :: us, k => .letLit u .unit .unit (prefixUnits us k)

/-- Every LCNF parameter that ingest classifies as a world token is `lcVoid` for the LCNF semantics. -/
def WorldParamsVoid (ps : List (Lean.Compiler.LCNF.Param .impure)) : Prop :=
  ∀ p ∈ ps, classifyImpureType? p.type = .ok .unit → isVoidType p.type = true

theorem lookup_bindUnits : ∀ (us : List VarId) (env : VarEnv) (y : VarId),
    (bindUnits us env).lookup? y = if y ∈ us then some Val.unit else env.lookup? y
  | [], env, y => by simp [bindUnits]
  | u :: us, env, y => by
    have ih := lookup_bindUnits us (env.bind u Val.unit) y
    simp only [bindUnits, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases hy : y = u
    · subst hy; simp [venv_lookup_bind_self]
    · rw [venv_lookup_bind_ne env Val.unit hy]
      simp [hy]

theorem VarAgree.congr {ctx : IngestCtx} {ρ : LEnv} {env1 env2 : VarEnv}
    (hE : ∀ y, env1.lookup? y = env2.lookup? y) (hA : VarAgree ctx ρ env1) : VarAgree ctx ρ env2 := by
  intro fv v hρ
  obtain ⟨vid, ty, hl, he⟩ := hA fv v hρ
  exact ⟨vid, ty, hl, by rw [← hE]; exact he⟩

/-- Executing the prefix is binding the units, in any order of the (distinct or not) ids. -/
theorem omni_prefixUnits {progN : ProgEnv} : ∀ (us : List VarId) (env : VarEnv) (jps : JPEnv) (h : Heap)
    (k : LNIR0.Code) (Q : Val → Heap → Prop),
    OmniEval progN (bindUnits us env) jps h k Q → OmniEval progN env jps h (prefixUnits us k) Q
  | [], _, _, _, _, _, hk => hk
  | u :: us, env, jps, h, k, Q, hk => by
    refine .letLit ?_
    exact omni_prefixUnits us _ jps h k Q (by simpa [bindUnits, evalLit] using hk)

/-- A fresh (below `nextVar`) id is not shadowed by the pending units. -/
theorem bindUnits_bind_comm {us : List VarId} {env : VarEnv} {x : VarId} (v : Val) (hx : x ∉ us) :
    ∀ y, (bindUnits us (env.bind x v)).lookup? y = ((bindUnits us env).bind x v).lookup? y := by
  intro y
  by_cases hy : y = x
  · subst hy; simp [lookup_bindUnits, hx, venv_lookup_bind_self]
  · rw [lookup_bindUnits, venv_lookup_bind_ne (bindUnits us env) v hy, lookup_bindUnits,
      venv_lookup_bind_ne env v hy]

theorem bpFold_agree_world : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (acc : List LNIR0.Param)
    (c : IngestCtx) (w : LNIR0.Code → LNIR0.Code)
    (r : List LNIR0.Param × IngestCtx × (LNIR0.Code → LNIR0.Code))
    (vs : List Val) (ρ ρ' : LEnv) (env : VarEnv) (us0 : List VarId),
    WorldParamsVoid ps →
    ps.foldlM bpStep (acc, c, w) = .ok r → bindL? ps vs ρ = some ρ' → CtxWF c →
    (∀ u ∈ us0, u < c.nextVar) → VarAgree c ρ (bindUnits us0 env) →
    ∃ newPs env' us, r.1 = acc ++ newPs ∧ (∀ k, r.2.2 k = w (prefixUnits us k)) ∧
      bindParamList newPs (eraseWorld ps vs) env = some env' ∧
      VarAgree r.2.1 ρ' (bindUnits (us0 ++ us) env') ∧ CtxWF r.2.1
  | [], acc, c, w, r, vs, ρ, ρ', env, us0, _, h, hb, hw, _, hA => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases vs with
    | nil =>
      simp only [bindL?, Option.some.injEq] at hb
      subst hb
      exact ⟨[], env, [], by simp, fun k => rfl, by simp [eraseWorld, bindParamList], by simpa using hA, hw⟩
    | cons _ _ => simp [bindL?] at hb
  | p :: ps, acc, c, w, r, vs, ρ, ρ', env, us0, hW, h, hb, hw, hfr, hA => by
    cases vs with
    | nil => simp [bindL?] at hb
    | cons v vs =>
      simp only [bindL?] at hb
      simp only [List.foldlM] at h
      obtain ⟨st', hs, h⟩ := bind_ok.1 h
      simp only [bpStep] at hs
      obtain ⟨ty, hty, hs⟩ := bind_ok.1 hs
      have hW' : WorldParamsVoid ps := fun q hq => hW q (List.mem_cons_of_mem _ hq)
      have hfr' : ∀ u ∈ us0, u < (c.allocVar p.fvarId ty).2.nextVar :=
        fun u hu => Nat.lt_succ_of_lt (hfr u hu)
      by_cases hu : ty = .unit
      · subst hu
        have hvoid : isVoidType p.type = true := hW p (List.mem_cons_self ..) hty
        simp only [show (LNIRType.unit == LNIRType.unit) = true from rfl, ite_true, Except.ok.injEq] at hs
        subst hs
        simp only [hvoid, ite_true] at hb
        have hA1 : VarAgree (c.allocVar p.fvarId .unit).2 (ρ.bind p.fvarId Val.unit)
            (bindUnits (us0 ++ [c.nextVar]) env) :=
          VarAgree.congr (fun y => by
            by_cases hy : y = c.nextVar
            · subst hy; simp [lookup_bindUnits, venv_lookup_bind_self]
            · rw [venv_lookup_bind_ne _ Val.unit hy]
              simp only [lookup_bindUnits, List.mem_append, List.mem_singleton, hy, or_false])
            (hA.bind hw p.fvarId .unit Val.unit)
        obtain ⟨newPs, env', us, h1, h2, h3, h4, h5⟩ :=
          bpFold_agree_world ps _ _ _ r vs _ ρ' env (us0 ++ [c.nextVar]) hW' h hb (allocVar_wf hw _ _)
            (fun u hu => by
              rcases List.mem_append.1 hu with hu | hu
              · exact Nat.lt_succ_of_lt (hfr u hu)
              · rw [List.mem_singleton.1 hu]; exact Nat.lt_succ_self _) hA1
        have hwp : isWorldParam p = true := by simp [isWorldParam, hty]
        refine ⟨newPs, env', c.nextVar :: us, h1, ?_, ?_, ?_, h5⟩
        · intro k; rw [h2]; rfl
        · simpa [eraseWorld, hwp] using h3
        · simpa [List.append_assoc] using h4
      · have hne : (ty == .unit) = false := by
          cases ty <;> first | rfl | exact absurd rfl hu
        have hvoid : isVoidType p.type = false := by
          cases hv : isVoidType p.type with
          | false => rfl
          | true =>
            exfalso
            have := classify_of_isVoidType hv
            rw [this] at hty; cases hty; exact hu rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hs
        subst hs
        simp only [hvoid, Bool.false_eq_true, ↓reduceIte] at hb
        have hfresh : c.nextVar ∉ us0 := fun hm => Nat.lt_irrefl _ (hfr _ hm)
        have hA1 : VarAgree (c.allocVar p.fvarId ty).2 (ρ.bind p.fvarId v)
            (bindUnits us0 (env.bind c.nextVar v)) :=
          VarAgree.congr (fun y => (bindUnits_bind_comm v hfresh y).symm) (hA.bind hw p.fvarId ty v)
        obtain ⟨newPs, env', us, h1, h2, h3, h4, h5⟩ :=
          bpFold_agree_world ps _ _ _ r vs _ ρ' _ us0 hW' h hb (allocVar_wf hw _ _) hfr' hA1
        have hwp : isWorldParam p = false := by
          simp only [isWorldParam, hty]; cases ty <;> first | rfl | exact absurd rfl hu
        refine ⟨{ id := c.nextVar, name := p.binderName.toString, ty := ty, borrow := p.borrow } :: newPs,
          env', us, by rw [h1]; simp; rfl, h2, ?_, h4, h5⟩
        simpa [eraseWorld, hwp, bindParamList] using h3

/-- Declaration entry with world parameters. From `bindL?` on the LCNF side, ingest's parameter binding
    (`bindParamList` over the kept parameters, then the `letLit … unit` prefix) yields an `LNIR0`
    environment `envN` that agrees with the LCNF entry environment, and any `OmniEval` of the lowered
    body from `envN` is an `OmniEval` of the declaration body from the real entry environment. -/
theorem decl_entry_world {d : Lean.Compiler.LCNF.Decl .impure} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)} {dN : LNIR0.Decl}
    (hlow : lowerImpureDecl d pkgPfx 16384 callees = .ok dN)
    {code : Lean.Compiler.LCNF.Code .impure} (hcode : d.value = .code code)
    (hW : WorldParamsVoid d.params.toList)
    {args : List Val} {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ) :
    ∃ ctx1 body ctxE envN, CtxWF ctx1 ∧ VarAgree ctx1 ρ envN ∧
      lowerImpureCode 16384 ctx1 code = .ok (body, ctxE) ∧
      ∃ envP, bindParamList dN.params (eraseWorld d.params.toList args) [] = some envP ∧
        ∀ (progN : ProgEnv) (h : Heap) (Q : Val → Heap → Prop),
          OmniEval progN envN [] h body Q → OmniEval progN envP [] h dN.body Q := by
  obtain ⟨code', params, ctx1, wrapBody, retTy, body, ctxE, -, hv, hb, -, hc, rfl⟩ := lowerImpureDecl_inv hlow
  rw [hcode] at hv
  cases hv
  rw [bindParams_eq] at hb
  obtain ⟨newPs, env', us, h1, h2, h3, h4, h5⟩ :=
    bpFold_agree_world _ [] _ id _ args [] ρ [] [] hW hb hbind (empty_wf _ _) (by simp)
      (VarAgree.nil _ _)
  simp only [List.nil_append] at h1 h4
  subst h1
  refine ⟨_, body, ctxE, bindUnits us env', h5, h4, hc, env', h3, ?_⟩
  intro progN h Q hev
  have := omni_prefixUnits us env' [] h body Q hev
  rw [show wrapBody body = prefixUnits us body from h2 body]
  exact this

/-- `ingest_sound` on the straight-line fragment `SL`, now for declarations with world (`lcVoid`)
    parameters. The only extra hypothesis is the checked predicate `WorldParamsVoid`. -/
theorem ingest_sound_SL_world {lp : LProg} {progN : ProgEnv} {d : Lean.Compiler.LCNF.Decl .impure}
    {pkgPfx : String} {callees : List (Lean.Name × CalleeInfo)} {dN : LNIR0.Decl}
    (hlow : lowerImpureDecl d pkgPfx 16384 callees = .ok dN)
    {code : Lean.Compiler.LCNF.Code .impure} (hcode : d.value = .code code) (hSL : SL code = true)
    (hW : WorldParamsVoid d.params.toList)
    {args : List Val} {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {h : Heap} {Q : Val → Heap → Prop} (hev : LCNFEval lp ρ [] h code Q) :
    ∃ envN, bindParamList dN.params (eraseWorld d.params.toList args) [] = some envN ∧
      OmniEval progN envN [] h dN.body Q := by
  obtain ⟨ctx1, body, ctxE, envN, hw, hA, hc, envP, hP, hk⟩ := decl_entry_world hlow hcode hW hbind
  exact ⟨envP, hP, hk progN h Q (sim_sl hev _ _ _ _ _ [] hSL hc hw hA)⟩

/-! ## Witnesses -/

/-- Smallest counterexample showing `WorldParamsVoid` cannot be dropped: a parameter of type `lcVoid α`
    is a world token for ingest (head `lcVoid`) but not for `LCNFEval` (`isVoidType` needs the bare constant). -/
theorem worldParamsVoid_counterexample (a : Lean.Expr) :
    classifyImpureType? (.app (.const ``lcVoid []) a) = .ok .unit ∧
    isVoidType (.app (.const ``lcVoid []) a) = false := ⟨rfl, rfl⟩

/-- Positive witness for the order-independence lemma: the units commute with a later binding. -/
theorem bindUnits_witness (env : VarEnv) :
    (bindUnits [3, 5] env).lookup? 5 = some Val.unit ∧ (bindUnits [3, 5] env).lookup? 7 = env.lookup? 7 := by
  refine ⟨?_, ?_⟩ <;> simp [lookup_bindUnits]

/-- Mutant: a prefix that forgot one world token would leave it unbound. -/
theorem bindUnits_mutant : (bindUnits [3] []).lookup? 5 ≠ some Val.unit := by
  rw [lookup_bindUnits]; simp [VarEnv.lookup?]

end LeanNative.Proofs.Ingest
