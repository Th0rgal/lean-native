import LeanNative.Semantics.LCNFEval
import LeanNative.Semantics.OmniEval
import LeanNative.Proofs.Ingest.IngestUnfold
import LeanNative.Proofs.Passes.WordClamp
import LeanNative.Proofs.Ingest.IngestRel

/-!
# Track C (stream C4): first simulation steps for `ingest_sound`

A variable-agreement relation between an LCNF environment and an `LNIR0` environment through an
`IngestCtx`, its preservation by a fresh `allocVar` binding, and the simulation of the straight-line,
heap-identical sub-fragment `SL` (`return`, `inc`, `dec`, `let` of a literal (small `Nat` or `uintN`/`usize`), `erased`,
`oproj`, `isShared`, argument-free `fvar` copy, nullary non-`Bool` constructor, `unbox` to a word of at most 32 bits) by induction on the
`LCNFEval` derivation, generalized over the context, the environments, the fuel and the join-point
tables. The heap relation here is equality: both sides perform the same `heapRcInc`/`heapRcDec`
and nothing else touches the heap.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-! ## Environment lemmas -/

theorem lenv_lookup_bind_self (ρ : LEnv) (x : FVarId) (v : Val) : (ρ.bind x v).lookup? x = some v := by
  simp [LEnv.bind, LEnv.lookup?, fvarId_beq_self]

theorem lenv_find_filter_ne : ∀ (ρ : LEnv) {x y : FVarId}, y ≠ x →
    (ρ.filter (·.1 != x)).find? (·.1 == y) = ρ.find? (·.1 == y)
  | [], _, _, _ => rfl
  | (z, w) :: ρ, x, y, hne => by
    by_cases hzx : z = x
    · subst hzx
      have hy : (z == y) = false := Bool.eq_false_iff.2 (fun h => hne (fvarId_beq_iff.1 h).symm)
      have hzz : (z != z) = false := by simp [bne, fvarId_beq_self]
      rw [List.filter_cons, ite_eq_right_of_eq_false _ _ (by simp [hzz]), List.find?_cons, hy]
      exact lenv_find_filter_ne ρ hne
    · have hzx' : (z == x) = false := Bool.eq_false_iff.2 (fun h => hzx (fvarId_beq_iff.1 h))
      have hz : (z != x) = true := by simp [bne, hzx']
      rw [List.filter_cons, ite_eq_left_of_eq_true _ _ (by simp [hz]), List.find?_cons, List.find?_cons]
      cases (z == y) <;> simp [lenv_find_filter_ne ρ hne]

theorem lenv_lookup_bind_ne (ρ : LEnv) {x y : FVarId} (v : Val) (hne : y ≠ x) :
    (ρ.bind x v).lookup? y = ρ.lookup? y := by
  have hxy : (x == y) = false := Bool.eq_false_iff.2 (fun h => hne (fvarId_beq_iff.1 h).symm)
  simp only [LEnv.bind, LEnv.lookup?, List.find?, hxy]
  rw [lenv_find_filter_ne ρ hne]

theorem venv_lookup_bind_self (e : VarEnv) (x : VarId) (v : Val) : (e.bind x v).lookup? x = some v := by
  simp [VarEnv.bind, VarEnv.lookup?]

theorem venv_lookup_bind_ne (e : VarEnv) {x y : VarId} (v : Val) (hne : y ≠ x) :
    (e.bind x v).lookup? y = e.lookup? y := by
  have hxy : (x == y) = false := by simpa using (Ne.symm hne)
  simp only [VarEnv.bind, VarEnv.lookup?, List.find?, hxy]
  congr 1
  induction e with
  | nil => rfl
  | cons p e ih =>
    obtain ⟨z, w⟩ := p
    by_cases hzx : z = x
    · subst hzx
      have hzy : (z == y) = false := by simpa using (Ne.symm hne)
      simp [List.filter, hzy, ih]
    · have hz : (z != x) = true := by simpa using hzx
      simp only [List.filter, hz, List.find?]
      split <;> simp_all

/-! ## Variable agreement -/

/-- Every LCNF variable bound in `ρ` is tracked by `ctx` and holds the same value in `env`. -/
def VarAgree (ctx : IngestCtx) (ρ : LEnv) (env : VarEnv) : Prop :=
  ∀ fv v, ρ.lookup? fv = some v → ∃ vid ty, ctx.lookupVar? fv = some (vid, ty) ∧ env.lookup? vid = some v

theorem VarAgree.lookup {ctx : IngestCtx} {ρ : LEnv} {env : VarEnv} (hA : VarAgree ctx ρ env)
    {fv : FVarId} {v : Val} {vid : VarId} {ty : LNIRType} (hρ : ρ.lookup? fv = some v)
    (hl : ctx.lookupVar? fv = some (vid, ty)) : env.lookup? vid = some v := by
  obtain ⟨vid', ty', hl', he⟩ := hA fv v hρ
  rw [hl] at hl'
  cases hl'
  exact he

/-- A fresh `allocVar` binding on both sides preserves agreement (freshness from `CtxWF`). -/
theorem VarAgree.bind {ctx : IngestCtx} {ρ : LEnv} {env : VarEnv} (hA : VarAgree ctx ρ env) (hw : CtxWF ctx)
    (fv : FVarId) (ty : LNIRType) (v : Val) :
    VarAgree (ctx.allocVar fv ty).2 (ρ.bind fv v) (env.bind ctx.nextVar v) := by
  intro fv' v' hρ
  by_cases he : fv' = fv
  · subst he
    rw [lenv_lookup_bind_self] at hρ
    cases hρ
    exact ⟨ctx.nextVar, ty, lookupVar_allocVar_self ctx fv' ty, venv_lookup_bind_self _ _ _⟩
  · rw [lenv_lookup_bind_ne ρ v he] at hρ
    obtain ⟨vid, ty', hl, hv⟩ := hA fv' v' hρ
    refine ⟨vid, ty', by rw [lookupVar_allocVar_ne ctx ty he]; exact hl, ?_⟩
    have hlt : vid < ctx.nextVar := hw.1 _ (lookupVar_mem hl)
    rw [venv_lookup_bind_ne env v (Nat.ne_of_lt hlt)]
    exact hv

/-- Bridge to C3's `VarRel` (entry-wise agreement on every non-world table entry): together with
    coverage of the LCNF environment by non-world table entries it gives `VarAgree`. -/
theorem varAgree_of_varRel {ctx : IngestCtx} {ρ : LEnv} {env : VarEnv} (hR : VarRel ctx.vars ρ env)
    (hcov : ∀ fv v, ρ.lookup? fv = some v → ∃ vid ty, ctx.lookupVar? fv = some (vid, ty) ∧ ty ≠ .unit) :
    VarAgree ctx ρ env := by
  intro fv v hρ
  obtain ⟨vid, ty, hl, hty⟩ := hcov fv v hρ
  refine ⟨vid, ty, hl, ?_⟩
  have := hR fv vid ty (by rw [varsLookup_ctx]; exact hl) hty
  rw [← this]
  exact hρ

/-! ## The straight-line, heap-preserving sub-fragment -/

theorem clamp_self_of_lt (s : ScalarTy) (x : BitVec 64) (h : x.toNat < 2 ^ s.bits) : s.clamp x = x :=
  BitVec.eq_of_toNat_eq (by rw [LeanNative.Proofs.Passes.WordClamp.clamp_toNat, Nat.mod_eq_of_lt h])

theorem litOf_word_clamp {lv : Lean.Compiler.LCNF.LitValue} {s : ScalarTy} {x : BitVec 64} {ty : LNIRType}
    (h : litOf lv = .ok (.word s x, ty)) : s.clamp x = x := by
  cases lv with
  | uint8 v =>
    simp only [litOf, Except.ok.injEq, Prod.mk.injEq, LNIR0.Lit.word.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    apply clamp_self_of_lt
    have := v.toNat_lt
    simp [ScalarTy.bits]; omega
  | uint16 v =>
    simp only [litOf, Except.ok.injEq, Prod.mk.injEq, LNIR0.Lit.word.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    apply clamp_self_of_lt
    have := v.toNat_lt
    simp [ScalarTy.bits]; omega
  | uint32 v =>
    simp only [litOf, Except.ok.injEq, Prod.mk.injEq, LNIR0.Lit.word.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    apply clamp_self_of_lt
    have := v.toNat_lt
    simp [ScalarTy.bits]; omega
  | uint64 v =>
    simp only [litOf, Except.ok.injEq, Prod.mk.injEq, LNIR0.Lit.word.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    apply clamp_self_of_lt
    simpa [ScalarTy.bits] using v.toBitVec.isLt
  | usize v =>
    simp only [litOf, Except.ok.injEq, Prod.mk.injEq, LNIR0.Lit.word.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    apply clamp_self_of_lt
    have h1 := v.toBitVec.isLt
    have h2 : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    simp only [ScalarTy.bits]
    first | exact h1 | exact Nat.lt_of_lt_of_le h1 h2
  | nat n => simp only [litOf] at h; split at h <;> simp at h
  | str _ => simp [litOf] at h

/-- The semantics' word types are classified alike by ingest. -/
theorem classify_of_scalarOfType {e : Lean.Expr} {s : ScalarTy} (h : scalarOfType? e = some s) :
    classifyImpureType? e = .ok (.scalar s) := by
  cases e <;> simp [scalarOfType?] at h
  rename_i n us
  simp only [classifyImpureType?]
  by_cases h1 : (n == ``UInt8 || n == ``Bool) = true
  · have h1' : n = ``UInt8 ∨ n = ``Bool := by simpa using h1
    simp only [h1', ↓reduceIte, Option.some.injEq] at h
    simp only [h1, ↓reduceIte]
    rw [h]
  · by_cases h2 : (n == ``UInt16) = true
    · simp_all
    · by_cases h3 : (n == ``UInt32) = true
      · simp_all
      · by_cases h4 : (n == ``UInt64) = true
        · simp_all
        · by_cases h5 : (n == ``USize) = true
          · simp_all
          · simp_all

def slValue (ty : Lean.Expr) : Lean.Compiler.LCNF.LetValue .impure → Bool
  | .unbox .. => match scalarOfType? ty with
    | some s => decide (s.bits ≤ 32)
    | none => false
  | .lit (.str _) => false
  | .lit _ => true
  | .erased => true
  | .oproj .. => true
  | .isShared .. => true
  | .fvar _ args => args.isEmpty
  | .ctor c _ => !isBoolCtor c && c.size == 0 && c.usize == 0 && c.ssize == 0
  | _ => false

def SL : Lean.Compiler.LCNF.Code .impure → Bool
  | .return _ => true
  | .let d k => slValue d.type d.value && SL k
  | .inc _ _ _ _ k => SL k
  | .dec _ _ _ _ _ k => SL k
  | _ => false

/-- Simulation of the straight-line sub-fragment: an `LCNFEval` derivation of `SL` code transfers to
    `OmniEval` of its lowering, from any agreeing `LNIR0` environment, any join-point table and the same
    heap. Generalized over `IngestCtx`, both environments and the fuel (the shape `ingest_sound`'s
    induction takes). -/
theorem sim_sl {lp : LProg} {progN : ProgEnv} {ρ : LEnv} {jps : List LJPEntry} {h : Heap}
    {code : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop} (hev : LCNFEval lp ρ jps h code Q) :
    ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv) (jpsN : JPEnv),
      SL code = true → lowerImpureCode n ctx code = .ok (c, ctx') → CtxWF ctx → VarAgree ctx ρ env →
      OmniEval progN env jpsN h c Q := by
  induction hev with
  | ret hx hwf hQ =>
    intro n ctx c ctx' env jpsN _ hl hw hA
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨vid, ty, hlk, rfl, -⟩ := lower_return_inv hl
      exact .ret (hA.lookup hx hlk) hwf hQ
  | @lit ρ jps h d lv v k Q hv hlv _ ih =>
    intro n ctx c ctx' env jpsN hs hl hw hA
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨litVal', ty, k', hlo, hk, rfl⟩ := lower_let_lit_inv hv hl
      simp only [SL, hv, Bool.and_eq_true] at hs
      cases lv with
      | nat m =>
        simp only [litOf] at hlo
        split at hlo
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hlo
          obtain ⟨rfl, rfl⟩ := hlo
          simp only [litVal] at hlv
          split at hlv
          · cases hlv
            exact .letLit (ih n _ _ _ _ jpsN hs.2 hk (allocVar_wf hw _ _) (hA.bind hw _ _ _))
          · cases hlv
        · cases hlo
      | str _ => simp [slValue] at hs
      | _ =>
        have hlo' := hlo
        simp only [litOf, Except.ok.injEq, Prod.mk.injEq] at hlo
        obtain ⟨rfl, rfl⟩ := hlo
        have hc := litOf_word_clamp hlo'
        simp only [litVal, Option.some.injEq] at hlv
        subst hlv
        refine .letLit ?_
        simp only [evalLit, hc]
        exact ih n _ _ _ _ jpsN hs.2 hk (allocVar_wf hw _ _) (hA.bind hw _ _ _)
  | @erased ρ jps h d k Q hv _ ih =>
    intro n ctx c ctx' env jpsN hs hl hw hA
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨k', hk, rfl⟩ := lower_let_erased_inv hv hl
      simp only [SL, hv, Bool.and_eq_true] at hs
      exact .letLit (ih n _ _ _ _ jpsN hs.2 hk (allocVar_wf hw _ _) (hA.bind hw _ _ _))
  | @oproj ρ jps h d i y a o v k Q hv hy ha hi _ ih =>
    intro n ctx c ctx' env jpsN hs hl hw hA
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨srcId, sty, k', hlk, hk, rfl⟩ := lower_let_oproj_inv hv hl
      simp only [SL, hv, Bool.and_eq_true] at hs
      refine .letOp (argVals := [.ptr a]) ?_ ?_ (ih n _ _ _ _ jpsN hs.2 hk (allocVar_wf hw _ _) (hA.bind hw _ _ _))
      · simp [hA.lookup hy hlk]
      · simp [evalPrimOp, ha, hi]
  | @isShared ρ jps h d y a o k Q hv hy ha _ ih =>
    intro n ctx c ctx' env jpsN hs hl hw hA
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨srcId, sty, k', hlk, hk, rfl⟩ := lower_let_isShared_inv hv hl
      simp only [SL, hv, Bool.and_eq_true] at hs
      refine .letOp (argVals := [.ptr a]) ?_ ?_ (ih n _ _ _ _ jpsN hs.2 hk (allocVar_wf hw _ _) (hA.bind hw _ _ _))
      · simp [hA.lookup hy hlk]
      · by_cases hr : o.rc = 1 <;> simp [evalPrimOp, ha, hr]
  | @fvarCopy ρ jps h d f v k Q hv hf hwf _ ih =>
    intro n ctx c ctx' env jpsN hs hl hw hA
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨dstTy, fId, fTy, k', -, hlk, hk, rfl⟩ := lower_let_fvar_copy_inv hv rfl hl
      simp only [SL, hv, Bool.and_eq_true] at hs
      refine .letOp (argVals := [v]) ?_ ?_ (ih n _ _ _ _ jpsN hs.2 hk (allocVar_wf hw _ _) (hA.bind hw _ _ _))
      · simp [hA.lookup hf hlk]
      · simp [evalPrimOp, hwf]
  | @ctorNullary ρ jps h d cinfo args k Q hv hb hs0 hu0 hss0 _ ih =>
    intro n ctx c ctx' env jpsN hs hl hw hA
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      simp only [isBoolCtor, Bool.or_eq_false_iff] at hb
      have hz : (cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0) = true := by simp [hs0, hu0, hss0]
      obtain ⟨k', hk, rfl⟩ := lower_let_ctor_nullary_inv hv hb.1 hb.2 hz hl
      simp only [SL, hv, Bool.and_eq_true] at hs
      exact .letLit (ih n _ _ _ _ jpsN hs.2 hk (allocVar_wf hw _ _) (hA.bind hw _ _ _))
  | inc hy _ hinc _ ih =>
    intro n ctx c ctx' env jpsN hs hl hw hA
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨vid, ty, k', hlk, hk, rfl⟩ := lower_inc_inv hl
      simp only [SL] at hs
      exact .rcInc (hA.lookup hy hlk) hinc (ih n _ _ _ _ jpsN hs hk hw hA)
  | dec hy _ hdec _ ih =>
    intro n ctx c ctx' env jpsN hs hl hw hA
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨vid, ty, k', hlk, hk, rfl⟩ := lower_dec_inv hl
      simp only [SL] at hs
      exact .rcDec (hA.lookup hy hlk) hdec (ih n _ _ _ _ jpsN hs hk hw hA)
  | @unboxSmall ρ jps h d y s m k Q hv hs1 hbits hy _ ih =>
    intro n ctx c ctx' env jpsN hs hl hw hA
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨srcId, sty, s', k', hty, hlk, hk, rfl⟩ := lower_let_unbox_inv hv hl
      rw [classify_of_scalarOfType hs1] at hty
      cases hty
      simp only [SL, hv, Bool.and_eq_true] at hs
      simp only [hbits, ↓reduceIte]
      refine .letOp (argVals := [.imm m]) ?_ ?_ (ih n _ _ _ _ jpsN hs.2 hk (allocVar_wf hw _ _) (hA.bind hw _ _ _))
      · simp [hA.lookup hy hlk]
      · simp [evalPrimOp, hbits]
  | unboxWide hv hs1 hbits _ _ _ _ _ =>
    intro _ _ _ _ _ _ hs
    simp only [SL, hv, slValue, hs1, Bool.and_eq_true, decide_eq_true_eq] at hs
    omega
  | _ =>
    intro _ _ _ _ _ _ hs
    simp_all [SL, slValue]

/-! ## Declaration entry (no world parameters) and the `SL` instance of `ingest_sound` -/

theorem VarAgree.nil (ctx : IngestCtx) (env : VarEnv) : VarAgree ctx [] env := by
  intro fv v h; simp [LEnv.lookup?] at h

/-- Binding non-world parameters: `bindParams` and `bindL?` / `bindParamList` agree step by step. -/
theorem bpFold_agree : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (acc : List LNIR0.Param)
    (c : IngestCtx) (w : LNIR0.Code → LNIR0.Code) (r : List LNIR0.Param × IngestCtx × (LNIR0.Code → LNIR0.Code))
    (vs : List Val) (ρ ρ' : LEnv) (env : VarEnv),
    (∀ p ∈ ps, classifyImpureType? p.type ≠ .ok .unit) →
    ps.foldlM bpStep (acc, c, w) = .ok r → bindL? ps vs ρ = some ρ' → CtxWF c → VarAgree c ρ env →
    ∃ newPs env', r.1 = acc ++ newPs ∧ r.2.2 = w ∧ bindParamList newPs vs env = some env' ∧
      VarAgree r.2.1 ρ' env' ∧ CtxWF r.2.1
  | [], acc, c, w, r, vs, ρ, ρ', env, _, h, hb, hw, hA => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases vs with
    | nil =>
      simp only [bindL?, Option.some.injEq] at hb
      subst hb
      exact ⟨[], env, by simp, rfl, rfl, hA, hw⟩
    | cons _ _ => simp [bindL?] at hb
  | p :: ps, acc, c, w, r, vs, ρ, ρ', env, hnv, h, hb, hw, hA => by
    cases vs with
    | nil => simp [bindL?] at hb
    | cons v vs =>
      simp only [bindL?] at hb
      simp only [List.foldlM] at h
      obtain ⟨st', hs, h⟩ := bind_ok.1 h
      simp only [bpStep] at hs
      obtain ⟨ty, hty, hs⟩ := bind_ok.1 hs
      have hne : ty ≠ .unit := fun he => hnv p (by simp) (he ▸ hty)
      have hvoid : isVoidType p.type = false := by
        cases hpt : p.type <;> simp [isVoidType]
        rename_i n _
        intro hn
        apply hne
        rw [hpt] at hty
        simp only [classifyImpureType?] at hty
        subst hn
        simp at hty
        exact hty.symm
      simp only [hvoid, Bool.false_eq_true, ↓reduceIte] at hb
      have hbeq : (ty == .unit) = false := by
        cases ty <;> first | rfl | exact absurd rfl hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hs
      subst hs
      obtain ⟨newPs, env', h1, h2, h3, h4, h5⟩ :=
        bpFold_agree ps _ _ _ r vs _ ρ' _ (fun q hq => hnv q (by simp [hq])) h hb (allocVar_wf hw _ _)
          (hA.bind hw p.fvarId ty v)
      refine ⟨{ id := c.nextVar, name := p.binderName.toString, ty := ty, borrow := p.borrow } :: newPs, env',
        by rw [h1]; simp; rfl, h2, ?_, h4, h5⟩
      simp only [bindParamList]
      exact h3

/-- `ingest_sound` on the straight-line fragment `SL`, for declarations without world (`lcVoid`)
    parameters (where `eraseWorld` is the identity): the brief §3 conclusion, with C1's `bindL?`
    entry hypothesis. -/
theorem ingest_sound_SL {lp : LProg} {progN : ProgEnv} {d : Lean.Compiler.LCNF.Decl .impure}
    {pkgPfx : String} {callees : List (Lean.Name × CalleeInfo)} {dN : LNIR0.Decl}
    (hlow : lowerImpureDecl d pkgPfx 16384 callees = .ok dN)
    {code : Lean.Compiler.LCNF.Code .impure} (hcode : d.value = .code code) (hSL : SL code = true)
    (hnv : ∀ p ∈ d.params.toList, classifyImpureType? p.type ≠ .ok .unit)
    {args : List Val} {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {h : Heap} {Q : Val → Heap → Prop} (hev : LCNFEval lp ρ [] h code Q) :
    ∃ envN, bindParamList dN.params args [] = some envN ∧ OmniEval progN envN [] h dN.body Q := by
  obtain ⟨code', params, ctx1, wrapBody, retTy, body, ctxE, -, hv, hb, -, hc, rfl⟩ := lowerImpureDecl_inv hlow
  rw [hcode] at hv
  cases hv
  rw [bindParams_eq] at hb
  obtain ⟨newPs, env', h1, h2, h3, h4, h5⟩ :=
    bpFold_agree _ [] _ id _ args [] ρ [] hnv hb hbind (empty_wf _ _) (VarAgree.nil _ _)
  simp only [List.nil_append] at h1
  simp only at h1 h2
  subst h1 h2
  exact ⟨env', h3, sim_sl hev _ _ _ _ _ [] hSL hc h5 h4⟩

end LeanNative.Proofs.Ingest
