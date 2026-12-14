import LeanNative.Proofs.Ingest.IngestUnfoldSim
import LeanNative.Proofs.Ingest.IngestUnfoldHyp
import LeanNative.Proofs.Ingest.IngestSimHeap
import LeanNative.Proofs.Ingest.IngestSimPrimStep

/-!
# Track C (stream C4): join points (`jp` / `jmp`) in the ingest simulation

`sim_cf` extends `sim_sl` to the control fragment `CF` (straight-line code, `Bool` constructors under
C1's `boolCidxOK`, scalar intrinsics via C2's `PrimAgree`/`resolveArgs_fvars_agree`, plus `jp`, `jmp`), for
world-free code: no `lcVoid` binder or parameter, so ingest's `stripWorldArgs` is the identity
(invariant `NoUnit` on `IngestCtx.vars`).

Join points are related by `JPOK k ctx jps jpsN` (no `inductive`: a `Nat`-indexed recursive
definition, `k` bounding the capture depth): every join point `ingest` resolves (`ctx.lookupJp? fv =
some jid`) that the LCNF table holds (`LJPEntry.mk fv ps capEnv capJps body`) has an `LNIR0` entry
`JPEntry.mk jid lps capEnvN capJpsN (wrapB lnB)` that is ingest's lowering of it in its defining
context `ctxD` (`jid = ctxD.nextJp`, `bindParams`, `lowerImpureCode`), with agreeing captured
environments and, recursively, related captured tables.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Ingest.PrimAgree

/-! ## The control fragment -/

def notVoidTy (ty : Lean.Expr) : Bool :=
  match classifyImpureType? ty with
  | .ok .unit => false
  | _ => true

theorem notVoidTy_ne {ty : Lean.Expr} (h : notVoidTy ty = true) : classifyImpureType? ty ≠ .ok .unit := by
  intro he; simp [notVoidTy, he] at h

/-- Let values of `CF`: `slValue`, `Bool` constructors with C1's `boolCidxOK`, scalar intrinsics
    (C2's `sim_fapPrim` route). -/
def cfValue (ty : Lean.Expr) : Lean.Compiler.LCNF.LetValue .impure → Bool
  | .ctor c args pf => (isBoolCtor c && boolCidxOK c) || slValue ty (.ctor c args pf)
  | .fap fn _ _ => (matchScalarPrimOp? fn).isSome
  | v => slValue ty v

def CF : Lean.Compiler.LCNF.Code .impure → Bool
  | .return _ => true
  | .let d k => cfValue d.type d.value && notVoidTy d.type && CF k
  | .inc _ _ _ _ k => CF k
  | .dec _ _ _ _ _ k => CF k
  | .jp (.mk _ _ ps _ body) k => ps.toList.all (fun p => notVoidTy p.type) && CF body && CF k
  | .jmp _ _ => true
  | _ => false

/-! ## Context invariants -/

def NoUnit (ctx : IngestCtx) : Prop := ∀ e ∈ ctx.vars, e.2.2 ≠ .unit

theorem NoUnit.alloc {ctx : IngestCtx} (h : NoUnit ctx) {ty : LNIRType} (hty : ty ≠ .unit) (fv : FVarId) :
    NoUnit (ctx.allocVar fv ty).2 := by
  intro e he
  simp only [IngestCtx.allocVar, List.mem_cons] at he
  rcases he with rfl | he
  · exact hty
  · exact h e he

theorem NoUnit.of_vars {c1 c2 : IngestCtx} (hv : c2.vars = c1.vars) (h : NoUnit c1) : NoUnit c2 := by
  intro e he; rw [hv] at he; exact h e he

theorem stripWorldArgs_noUnit {ctx : IngestCtx} (h : NoUnit ctx) (ids : List VarId) :
    stripWorldArgs ctx ids = ids := by
  unfold stripWorldArgs
  apply List.filter_eq_self.2
  intro vid _
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  intro e he hb
  obtain ⟨-, hb2⟩ := Bool.and_eq_true_iff.1 hb
  apply h e he
  revert hb2
  generalize e.2.2 = t
  cases t <;> first | (intro h; rfl) | (intro h; cases h) | simp

theorem VarAgree.of_vars {c1 c2 : IngestCtx} {ρ : LEnv} {env : VarEnv} (hv : c2.vars = c1.vars)
    (hA : VarAgree c1 ρ env) : VarAgree c2 ρ env := by
  intro fv v h
  obtain ⟨vid, ty, hl, he⟩ := hA fv v h
  refine ⟨vid, ty, ?_, he⟩
  simp only [IngestCtx.lookupVar?, hv] at hl ⊢
  exact hl

theorem lookupJp_allocJp (ctx : IngestCtx) (fid fv : FVarId) :
    (ctx.allocJp fid).2.lookupJp? fv = if fid == fv then some ctx.nextJp else ctx.lookupJp? fv := by
  unfold IngestCtx.lookupJp?
  simp only [IngestCtx.allocJp, List.find?_cons]
  cases hb : (fid == fv) <;> simp

theorem lookupJp_mem {ctx : IngestCtx} {fv : FVarId} {jid : JoinPointId} (h : ctx.lookupJp? fv = some jid) :
    (fv, jid) ∈ ctx.jps ∨ ∃ fv', (fv', jid) ∈ ctx.jps := by
  unfold IngestCtx.lookupJp? at h
  split at h
  · rename_i k j hf
    cases h
    exact Or.inr ⟨k, List.mem_of_find?_eq_some hf⟩
  · cases h

theorem lookupJp_lt {ctx : IngestCtx} (hw : CtxWF ctx) {fv : FVarId} {jid : JoinPointId}
    (h : ctx.lookupJp? fv = some jid) : jid < ctx.nextJp := by
  rcases lookupJp_mem h with hm | ⟨_, hm⟩ <;> exact hw.2.2.1 _ hm

theorem find?_filter_of {α : Type} (p q : α → Bool) (hpq : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter q).find? p = l.find? p
  | [] => rfl
  | x :: xs => by
    cases hq : q x
    · have hp : p x = false := by
        cases hpx : p x
        · rfl
        · rw [hpq x hpx] at hq; cases hq
      rw [List.filter_cons_of_neg (by simp [hq]), List.find?_cons_of_neg (by simp [hp])]
      exact find?_filter_of p q hpq xs
    · rw [List.filter_cons_of_pos hq, List.find?_cons, List.find?_cons]
      split
      · rfl
      · exact find?_filter_of p q hpq xs

/-- Folding `bindParams` over world-free parameters keeps the join-point table and `NoUnit`. -/
theorem bpFold_jps : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (st r),
    ps.foldlM bpStep st = .ok r → (∀ p ∈ ps, classifyImpureType? p.type ≠ .ok .unit) →
    r.2.1.jps = st.2.1.jps ∧ (NoUnit st.2.1 → NoUnit r.2.1)
  | [], st, r, h, _ => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, id⟩
  | p :: ps, ⟨acc, c, wrap⟩, r, h, hvf => by
    simp only [List.foldlM] at h
    obtain ⟨st', hs, h⟩ := bind_ok.1 h
    simp only [bpStep] at hs
    obtain ⟨ty, hty, hs⟩ := bind_ok.1 hs
    have hne : ty ≠ .unit := fun he => hvf p (by simp) (he ▸ hty)
    have hbeq : (ty == .unit) = false := by cases ty <;> first | rfl | exact absurd rfl hne
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hs
    subst hs
    obtain ⟨h1, h2⟩ := bpFold_jps ps _ r h (fun q hq => hvf q (by simp [hq]))
    exact ⟨h1, fun hn => h2 (hn.alloc hne _)⟩

/-! ## Join-point relation -/

/-- One LCNF join-point entry and its `LNIR0` entry, given the relation `R` for captured tables. -/
def ERelP (R : IngestCtx → List LJPEntry → JPEnv → Prop) (e : LJPEntry) (eN : JPEntry)
    (jid : JoinPointId) : Prop :=
  match e, eN with
  | .mk fid ps capEnv capJps body, .mk jid' lps capEnvN capJpsN bodyN =>
    jid' = jid ∧ ∃ (ctxD ctxBody : IngestCtx) (wrapB : LNIR0.Code → LNIR0.Code) (lnB : LNIR0.Code)
      (ctx2 : IngestCtx) (n' : Nat),
      CtxWF ctxD ∧ NoUnit ctxD ∧ jid = ctxD.nextJp ∧
      (∀ p ∈ ps, classifyImpureType? p.type ≠ .ok .unit) ∧
      bindParams (ctxD.allocJp fid).2 ps = .ok (lps, ctxBody, wrapB) ∧
      lowerImpureCode n' ctxBody body = .ok (lnB, ctx2) ∧ bodyN = wrapB lnB ∧ CF body = true ∧
      VarAgree ctxD capEnv capEnvN ∧ R ctxD capJps capJpsN

/-- Join-point tables related up to capture depth `k`. -/
def JPOK : Nat → IngestCtx → List LJPEntry → JPEnv → Prop
  | 0, ctx, jps, _ => ∀ fv jid e, ctx.lookupJp? fv = some jid → jps.find? (fun e => e.id == fv) = some e → False
  | k + 1, ctx, jps, jpsN => ∀ fv jid e, ctx.lookupJp? fv = some jid →
      jps.find? (fun e => e.id == fv) = some e →
      ∃ eN, jpsN.find? (fun e => e.id == jid) = some eN ∧ ERelP (JPOK k) e eN jid

theorem ERelP_mono {R R' : IngestCtx → List LJPEntry → JPEnv → Prop}
    (hm : ∀ c a b, R c a b → R' c a b) {e eN jid} (h : ERelP R e eN jid) : ERelP R' e eN jid := by
  cases e; cases eN
  obtain ⟨h1, ctxD, ctxBody, wrapB, lnB, ctx2, n', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  exact ⟨h1, ctxD, ctxBody, wrapB, lnB, ctx2, n', a1, a2, a3, a4, a5, a6, a7, a8, a9, hm _ _ _ a10⟩

theorem JPOK_mono : ∀ (k : Nat) (ctx : IngestCtx) (jps : List LJPEntry) (jpsN : JPEnv),
    JPOK k ctx jps jpsN → JPOK (k + 1) ctx jps jpsN
  | 0, _, _, _, h => fun fv jid e h1 h2 => (h fv jid e h1 h2).elim
  | k + 1, _, _, _, h => fun fv jid e h1 h2 => by
    obtain ⟨eN, hf, hr⟩ := h fv jid e h1 h2
    exact ⟨eN, hf, ERelP_mono (JPOK_mono k) hr⟩

theorem JPOK_get {k : Nat} {ctx : IngestCtx} {jps : List LJPEntry} {jpsN : JPEnv} (h : JPOK k ctx jps jpsN)
    {fv jid e} (h1 : ctx.lookupJp? fv = some jid) (h2 : jps.find? (fun e => e.id == fv) = some e) :
    ∃ eN, jpsN.find? (fun e => e.id == jid) = some eN ∧ ERelP (JPOK k) e eN jid := by
  cases k with
  | zero => exact (h fv jid e h1 h2).elim
  | succ k =>
    obtain ⟨eN, hf, hr⟩ := h fv jid e h1 h2
    exact ⟨eN, hf, ERelP_mono (JPOK_mono k) hr⟩

theorem JPOK_ctx {k : Nat} {c1 c2 : IngestCtx} {jps : List LJPEntry} {jpsN : JPEnv}
    (hj : c2.jps = c1.jps) (h : JPOK k c1 jps jpsN) : JPOK k c2 jps jpsN := by
  have hl : ∀ fv, c2.lookupJp? fv = c1.lookupJp? fv := fun fv => by
    unfold IngestCtx.lookupJp?; rw [hj]
  cases k with
  | zero => exact fun fv jid e h1 h2 => h fv jid e (by rw [← hl]; exact h1) h2
  | succ k => exact fun fv jid e h1 h2 => h fv jid e (by rw [← hl]; exact h1) h2

theorem ljp_id_beq {fid fv : FVarId} {ps capEnv capJps body} :
    ((LJPEntry.mk fid ps capEnv capJps body).id == fv) = (fid == fv) := rfl

/-- Defining a join point extends both tables in step. -/
theorem JPOK_jp {k : Nat} {ctx : IngestCtx} (hw : CtxWF ctx) {jps : List LJPEntry} {jpsN : JPEnv}
    (hJ : JPOK k ctx jps jpsN) {fid ps ρ body lps env bodyN}
    (hE : ERelP (JPOK k) (.mk fid ps ρ jps body) (.mk ctx.nextJp lps env jpsN bodyN) ctx.nextJp) :
    JPOK (k + 1) (ctx.allocJp fid).2 (.mk fid ps ρ jps body :: jps.filter (fun e => e.id != fid))
      (.mk ctx.nextJp lps env jpsN bodyN :: jpsN.filter (fun e => e.id != ctx.nextJp)) := by
  intro fv jid e h1 h2
  rw [lookupJp_allocJp] at h1
  by_cases hf : (fid == fv) = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h1
    subst h1
    rw [List.find?_cons_of_pos (by rw [ljp_id_beq]; exact hf), Option.some.injEq] at h2
    subst h2
    exact ⟨_, List.find?_cons_of_pos (by simp [JPEntry.id]), hE⟩
  · have hf' : (fid == fv) = false := by simpa using hf
    simp only [hf', Bool.false_eq_true, ↓reduceIte] at h1
    rw [List.find?_cons_of_neg (by rw [ljp_id_beq]; simp [hf'])] at h2
    rw [find?_filter_of _ _ (fun x hx => by
      have : x.id = fv := fvarId_beq_iff.1 hx
      have hne : fv ≠ fid := fun he => by subst he; simp [fvarId_beq_self] at hf'
      simp only [bne, Bool.not_eq_true']; rw [this]
      cases hb : (fv == fid)
      · rfl
      · exact absurd (fvarId_beq_iff.1 hb) hne)] at h2
    obtain ⟨eN, hfN, hr⟩ := JPOK_get hJ h1 h2
    have hlt := lookupJp_lt hw h1
    refine ⟨eN, ?_, hr⟩
    rw [List.find?_cons_of_neg (by
      show ¬ (ctx.nextJp == jid) = true
      intro he; rw [beq_iff_eq.1 he] at hlt; exact Nat.lt_irrefl _ hlt)]
    rw [find?_filter_of _ _ (fun x hx => by
      have hx' : x.id = jid := beq_iff_eq.1 hx
      show (x.id != ctx.nextJp) = true
      rw [bne_iff_ne, hx']; exact Nat.ne_of_lt hlt)]
    exact hfN

/-! ## Argument resolution -/

theorem c4_resolveArgs_sim {progN : ProgEnv} {jpsN : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {ρ : LEnv}
    (K : LNIR0.Code) : ∀ (args : List (Lean.Compiler.LCNF.Arg .impure)) (ctx : IngestCtx) (ids : List VarId)
    (ctx' : IngestCtx) (w : LNIR0.Code → LNIR0.Code) (vs : List Val) (env : VarEnv),
    resolveArgs ctx args = .ok (ids, ctx', w) → args.mapM (argVal ρ) = some vs → VarAgree ctx ρ env →
    CtxWF ctx →
    (∀ env', (∀ x, x < ctx.nextVar → env'.lookup? x = env.lookup? x) → ids.mapM env'.lookup? = some vs →
      OmniEval progN env' jpsN h K Q) →
    OmniEval progN env jpsN h (w K) Q
  | [], ctx, ids, ctx', w, vs, env, hr, hv, _, _, hK => by
    simp only [resolveArgs, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    simp only [List.mapM_nil] at hv
    cases hv
    exact hK env (fun _ _ => rfl) rfl
  | a :: rest, ctx, ids, ctx', w, vs, env, hr, hv, hA, hw, hK => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at hv
    cases a with
    | fvar fv =>
      simp only [resolveArgs] at hr
      split at hr
      · rename_i vid ty hlk
        obtain ⟨⟨restIds, c2, wrapRest⟩, hr', hr⟩ := bind_ok.1 hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        cases hx : ρ.lookup? fv with
        | none => simp [argVal, hx] at hv
        | some v =>
          cases hvs : rest.mapM (argVal ρ) with
          | none => simp [argVal, hx, hvs] at hv
          | some vs' =>
            simp only [argVal, hx, hvs, Option.bind_some] at hv
            cases hv
            have hlt : vid < ctx.nextVar := hw.1 _ (lookupVar_mem hlk)
            refine c4_resolveArgs_sim K rest ctx restIds _ wrapRest vs' env hr' hvs hA hw ?_
            intro env' hb hm
            refine hK env' hb ?_
            simp only [List.mapM_cons, hb vid hlt, hA.lookup hx hlk, hm, Option.bind_eq_bind, Option.bind_some]
            rfl
      · cases hr
    | erased =>
      simp only [resolveArgs] at hr
      obtain ⟨⟨restIds, c2, wrapRest⟩, hr', hr⟩ := bind_ok.1 hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      cases hvs : rest.mapM (argVal ρ) with
      | none => simp [argVal, hvs] at hv
      | some vs' =>
        simp only [argVal, hvs, Option.bind_some] at hv
        cases hv
        refine .letLit ?_
        refine c4_resolveArgs_sim K rest ctx.allocTemp.2 restIds _ wrapRest vs' _ hr' hvs
          ((hA.temp hw (Nat.le_refl _) _).of_vars rfl) (allocTemp_wf hw) ?_
        intro env' hb hm
        have htmp : env'.lookup? ctx.nextVar = some (.imm 0) := by
          rw [hb _ (Nat.lt_succ_self _)]; exact venv_lookup_bind_self _ _ _
        refine hK env' (fun x hx => ?_) ?_
        · rw [hb x (Nat.lt_succ_of_lt hx)]
          exact venv_lookup_bind_ne _ _ (Nat.ne_of_lt hx)
        · have he : ctx.allocTemp.fst = ctx.nextVar := rfl
          rw [he, List.mapM_cons, htmp, hm]; rfl
    | type _ hp => cases hp

/-! ## The simulation on `CF` -/

theorem ite_eq_or {α : Type} {P : Prop} [Decidable P] {a b c : α} :
    (if P then a else b) = c ↔ (P ∧ a = c) ∨ (¬P ∧ b = c) := by
  by_cases hP : P <;> simp [hP]

/-- Scalar intrinsics never produce a world token. -/
theorem matchScalarPrimOp?_ty {fn : Lean.Name} {op : LNIR0.PrimOp} {ty : LNIRType}
    (h : matchScalarPrimOp? fn = some (op, ty)) : ty ≠ .unit := by
  unfold matchScalarPrimOp? at h
  intro hty; subst hty
  simp (config := {maxSteps := 5000000}) only [ite_eq_or, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
    and_false, or_false] at h

theorem obj_ne_unit : LNIRType.obj ≠ .unit := fun h => by cases h
theorem scalar_ne_unit (s : ScalarTy) : LNIRType.scalar s ≠ .unit := fun h => by cases h

/-- Simulation of the control fragment `CF`: an `LCNFEval` derivation transfers to `OmniEval` of the
    lowering from any agreeing environment and any related join-point table, with the same heap.
    Generalized over `IngestCtx`, fuel, environments and the capture depth `k`. -/
theorem sim_cf {lp : LProg} {progN : ProgEnv} {ρ : LEnv} {jps : List LJPEntry} {h : Heap}
    {code : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop} (hev : LCNFEval lp ρ jps h code Q) :
    ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv) (jpsN : JPEnv) (kk : Nat),
      CF code = true → lowerImpureCode n ctx code = .ok (c, ctx') → CtxWF ctx → NoUnit ctx →
      VarAgree ctx ρ env → JPOK kk ctx jps jpsN → OmniEval progN env jpsN h c Q := by
  induction hev with
  | ret hx hwf hQ =>
    intro n ctx c ctx' env jpsN kk _ hl hw _ hA _
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨vid, ty, hlk, rfl, -⟩ := lower_return_inv hl
      exact .ret (hA.lookup hx hlk) hwf hQ
  | @lit ρ jps h d lv v k Q hv hlv _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨litVal', ty, k', hlo, hk, rfl⟩ := lower_let_lit_inv hv hl
      simp only [CF, hv, Bool.and_eq_true] at hs
      cases lv with
      | nat m =>
        simp only [litOf] at hlo
        split at hlo
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hlo
          obtain ⟨rfl, rfl⟩ := hlo
          simp only [litVal] at hlv
          split at hlv
          · cases hlv
            exact .letLit (ih n _ _ _ _ jpsN kk hs.2 hk (allocVar_wf hw _ _) (hn.alloc obj_ne_unit _)
              (hA.bind hw _ _ _) (JPOK_ctx (c1 := ctx) rfl hJ))
          · cases hlv
        · cases hlo
      | str _ => simp [cfValue, slValue] at hs
      | _ =>
        have hlo' := hlo
        simp only [litOf, Except.ok.injEq, Prod.mk.injEq] at hlo
        obtain ⟨rfl, rfl⟩ := hlo
        have hc := litOf_word_clamp hlo'
        simp only [litVal, Option.some.injEq] at hlv
        subst hlv
        refine .letLit ?_
        simp only [evalLit, hc]
        exact ih n _ _ _ _ jpsN kk hs.2 hk (allocVar_wf hw _ _) (hn.alloc (scalar_ne_unit _) _)
          (hA.bind hw _ _ _) (JPOK_ctx (c1 := ctx) rfl hJ)
  | @erased ρ jps h d k Q hv _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨k', hk, rfl⟩ := lower_let_erased_inv hv hl
      simp only [CF, hv, Bool.and_eq_true] at hs
      exact .letLit (ih n _ _ _ _ jpsN kk hs.2 hk (allocVar_wf hw _ _) (hn.alloc obj_ne_unit _)
        (hA.bind hw _ _ _) (JPOK_ctx (c1 := ctx) rfl hJ))
  | @oproj ρ jps h d i y a o v k Q hv hy ha hi _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨srcId, sty, k', hlk, hk, rfl⟩ := lower_let_oproj_inv hv hl
      simp only [CF, hv, Bool.and_eq_true] at hs
      refine .letOp (argVals := [.ptr a]) ?_ ?_ (ih n _ _ _ _ jpsN kk hs.2 hk (allocVar_wf hw _ _)
        (hn.alloc obj_ne_unit _) (hA.bind hw _ _ _) (JPOK_ctx (c1 := ctx) rfl hJ))
      · simp [hA.lookup hy hlk]
      · simp [evalPrimOp, ha, hi]
  | @isShared ρ jps h d y a o k Q hv hy ha _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨srcId, sty, k', hlk, hk, rfl⟩ := lower_let_isShared_inv hv hl
      simp only [CF, hv, Bool.and_eq_true] at hs
      refine .letOp (argVals := [.ptr a]) ?_ ?_ (ih n _ _ _ _ jpsN kk hs.2 hk (allocVar_wf hw _ _)
        (hn.alloc (scalar_ne_unit _) _) (hA.bind hw _ _ _) (JPOK_ctx (c1 := ctx) rfl hJ))
      · simp [hA.lookup hy hlk]
      · by_cases hr : o.rc = 1 <;> simp [evalPrimOp, ha, hr]
  | @fvarCopy ρ jps h d f v k Q hv hf hwf _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨dstTy, fId, fTy, k', hcl, hlk, hk, rfl⟩ := lower_let_fvar_copy_inv hv rfl hl
      simp only [CF, hv, Bool.and_eq_true] at hs
      have hne : dstTy ≠ .unit := fun he => notVoidTy_ne hs.1.2 (he ▸ hcl)
      refine .letOp (argVals := [v]) ?_ ?_ (ih n _ _ _ _ jpsN kk hs.2 hk (allocVar_wf hw _ _)
        (hn.alloc hne _) (hA.bind hw _ _ _) (JPOK_ctx (c1 := ctx) rfl hJ))
      · simp [hA.lookup hf hlk]
      · simp [evalPrimOp, hwf]
  | @ctorNullary ρ jps h d cinfo args k Q hv hb hs0 hu0 hss0 _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      simp only [isBoolCtor, Bool.or_eq_false_iff] at hb
      have hz : (cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0) = true := by simp [hs0, hu0, hss0]
      obtain ⟨k', hk, rfl⟩ := lower_let_ctor_nullary_inv hv hb.1 hb.2 hz hl
      simp only [CF, hv, Bool.and_eq_true] at hs
      exact .letLit (ih n _ _ _ _ jpsN kk hs.2 hk (allocVar_wf hw _ _) (hn.alloc obj_ne_unit _)
        (hA.bind hw _ _ _) (JPOK_ctx (c1 := ctx) rfl hJ))
  | inc hy _ hinc _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨vid, ty, k', hlk, hk, rfl⟩ := lower_inc_inv hl
      simp only [CF] at hs
      exact .rcInc (hA.lookup hy hlk) hinc (ih n _ _ _ _ jpsN kk hs hk hw hn hA hJ)
  | dec hy _ hdec _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨vid, ty, k', hlk, hk, rfl⟩ := lower_dec_inv hl
      simp only [CF] at hs
      exact .rcDec (hA.lookup hy hlk) hdec (ih n _ _ _ _ jpsN kk hs hk hw hn hA hJ)
  | @unboxSmall ρ jps h d y s m k Q hv hs1 hbits hy _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨srcId, sty, s', k', hty, hlk, hk, rfl⟩ := lower_let_unbox_inv hv hl
      rw [classify_of_scalarOfType hs1] at hty
      cases hty
      simp only [CF, hv, Bool.and_eq_true] at hs
      simp only [hbits, ↓reduceIte]
      refine .letOp (argVals := [.imm m]) ?_ ?_ (ih n _ _ _ _ jpsN kk hs.2 hk (allocVar_wf hw _ _)
        (hn.alloc (scalar_ne_unit _) _) (hA.bind hw _ _ _) (JPOK_ctx (c1 := ctx) rfl hJ))
      · simp [hA.lookup hy hlk]
      · simp [evalPrimOp, hbits]
  | unboxWide hv hs1 hbits _ _ _ _ _ =>
    intro _ _ _ _ _ _ _ hs
    simp only [CF, hv, cfValue, slValue, hs1, Bool.and_eq_true, decide_eq_true_eq] at hs
    omega
  | @ctorBool ρ jps h d cinfo args k Q hv hb _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      simp only [CF, hv, cfValue, hb, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true] at hs
      have hcid : boolCidxOK cinfo = true := by
        rcases hs.1.1 with h1 | h1
        · exact h1
        · simp [slValue, hb] at h1
      have hcont : ∀ (b : BitVec 64), evalLit (.word .i8 b) = .word .i8 (BitVec.ofNat 64 cinfo.cidx) →
          ∀ k', lowerImpureCode n (ctx.allocVar d.fvarId (.scalar .i8)).2 k = .ok (k', ctx') →
          OmniEval progN env jpsN h (.letLit ctx.nextVar (.scalar .i8) (.word .i8 b) k') Q := by
        intro b hb' k' hk
        refine .letLit ?_
        rw [hb']
        exact ih n _ _ _ _ jpsN kk hs.2 hk (allocVar_wf hw _ _) (hn.alloc (scalar_ne_unit _) _)
          (hA.bind hw _ _ _) (JPOK_ctx (c1 := ctx) rfl hJ)
      by_cases hf : (cinfo.name == ``Bool.false) = true
      · obtain ⟨k', hk, rfl⟩ := lower_let_ctor_false_inv hv hf hl
        have h0 : cinfo.cidx = 0 := by
          have := (Bool.and_eq_true_iff.1 hcid).1
          simp only [bne, hf, Bool.not_true, Bool.false_or, beq_iff_eq] at this
          exact this
        exact hcont _ (by rw [h0]; decide) k' hk
      · have hf' : (cinfo.name == ``Bool.false) = false := by simpa using hf
        have ht : (cinfo.name == ``Bool.true) = true := by
          simp only [isBoolCtor, hf', Bool.false_or] at hb; exact hb
        obtain ⟨k', hk, rfl⟩ := lower_let_ctor_true_inv hv hf' ht hl
        have h1 : cinfo.cidx = 1 := by
          have := (Bool.and_eq_true_iff.1 hcid).2
          simp only [bne, ht, Bool.not_true, Bool.false_or, beq_iff_eq] at this
          exact this
        exact hcont _ (by rw [h1]; decide) k' hk
  | @fapPrim ρ jps h d fn args vs v k Q hv hvs hf _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      simp only [CF, hv, Bool.and_eq_true] at hs
      have hne := fap_prim_xor_call hf
      cases hm : matchScalarPrimOp? fn with
      | none => exact absurd hm hne
      | some p =>
        obtain ⟨op, opTy⟩ := p
        have hty := matchScalarPrimOp?_ty hm
        have hfv := fapPrim_args_fvars hvs hf
        by_cases hb : (opTy == .scalar .i1) = true
        · obtain ⟨argIds, ctx1, wrap, k', hr, hk, rfl⟩ := lower_let_fap_prim_i1_inv (pf := rfl) hv hm hb hl
          obtain ⟨rfl, rfl, hmap⟩ := resolveArgs_fvars_agree hA args.toList vs hvs hfv _ _ _ hr
          have hty1 : opTy = .scalar .i1 := (lnirType_beq_i1 opTy).1 hb
          have hcmp := lcnfScalarFap_agree_cmp hm hty1 vs h
          rw [hf] at hcmp
          obtain ⟨cbit, hcb, hz⟩ := Option.bind_eq_some_iff.1 hcmp
          have hA1 := allocTemp_varAgree hA hw cbit
          have hw1 := allocTemp_wf hw
          refine .letOp (argVals := vs) hmap hcb (.letOp (argVals := [cbit]) ?_ hz ?_)
          · simp [venv_lookup_bind_self]
          · exact ih n _ _ _ _ jpsN kk hs.2 hk (allocVar_wf hw1 _ _)
              ((hn.of_vars (c2 := ctx1.allocTemp.2) rfl).alloc (scalar_ne_unit _) _) (hA1.bind hw1 _ _ _)
              (JPOK_ctx (c1 := ctx1) rfl hJ)
        · have hb' : (opTy == .scalar .i1) = false := by simpa using hb
          obtain ⟨argIds, ctx1, wrap, k', hr, hk, rfl⟩ := lower_let_fap_prim_inv (pf := rfl) hv hm hb' hl
          obtain ⟨rfl, rfl, hmap⟩ := resolveArgs_fvars_agree hA args.toList vs hvs hfv _ _ _ hr
          have hty1 : opTy ≠ .scalar .i1 := fun he => hb ((lnirType_beq_i1 opTy).2 he)
          have hval := lcnfScalarFap_agree_val hm hty1 vs h
          rw [hf] at hval
          exact .letOp (argVals := vs) hmap hval (ih n _ _ _ _ jpsN kk hs.2 hk (allocVar_wf hw _ _)
            (hn.alloc hty _) (hA.bind hw _ _ _) (JPOK_ctx (c1 := ctx1) rfl hJ))
  | fapLocal hv _ hnp _ _ _ _ _ _ _ =>
    intro _ _ _ _ _ _ _ hs
    simp only [CF, hv, cfValue, Bool.and_eq_true, matchScalarPrimOp?_none_of_nonprim hnp] at hs
    simp at hs
  | fapExt hv _ hnp _ _ _ _ =>
    intro _ _ _ _ _ _ _ hs
    simp only [CF, hv, cfValue, Bool.and_eq_true, matchScalarPrimOp?_none_of_nonprim hnp] at hs
    simp at hs
  | @jp ρ jps h fid bn ps ty body k Q _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨lnParams, ctxBody, wrapBody, lnBody, ctx2, lnK, hbp, hlB, hlK, rfl⟩ := lower_jp_inv hl
      simp only [CF, Bool.and_eq_true, List.all_eq_true] at hs
      obtain ⟨⟨hvf, hcfB⟩, hcfK⟩ := hs
      have hvf' : ∀ p ∈ ps.toList, classifyImpureType? p.type ≠ .ok .unit := fun p hp => notVoidTy_ne (hvf p hp)
      have hE : ERelP (JPOK kk) (.mk fid ps.toList ρ jps body)
          (.mk ctx.nextJp lnParams env jpsN (wrapBody lnBody)) ctx.nextJp :=
        ⟨rfl, ctx, ctxBody, wrapBody, lnBody, ctx2, n, hw, hn, rfl, hvf', hbp, hlB, rfl, hcfB, hA, hJ⟩
      have hJ' := JPOK_jp hw hJ hE
      have hw1 := allocJp_wf hw fid
      have g1 := bindParams_grows hbp hw1
      have g2 := lower_grows n _ _ _ _ hlB g1.1
      have hwK := (Grows.reset hw1 g1 g2).1
      exact .jp (ih n _ _ _ _ _ (kk + 1) hcfK hlK hwK (hn.of_vars rfl) (hA.of_vars rfl) (JPOK_ctx (c1 := (ctx.allocJp fid).2) rfl hJ'))
  | @jmp ρ jps h fid args vs ps capEnv capJps body ρ' Q hargs hfind hbind _ ih =>
    intro n ctx c ctx' env jpsN kk hs hl hw hn hA hJ
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
      obtain ⟨jpId, argIds, wrap, hlj, hr, rfl⟩ := lower_jmp_inv hl
      obtain ⟨eN, hfN, hE⟩ := JPOK_get hJ hlj hfind
      rcases eN with ⟨jid', lps, capEnvN, capJpsN, bodyN⟩
      have hE0 := hE
      obtain ⟨rfl, ctxD, ctxBody, wrapB, lnB, ctx2, n', hwD, hnD, hjid, hvf, hbp, hlB, rfl, hcfB, hAD, hJD⟩ := hE
      have hbp' := hbp
      rw [bindParams_eq] at hbp'
      obtain ⟨newPs, env'', h1, h2, h3, h4, h5⟩ :=
        bpFold_agree ps [] _ id _ vs capEnv ρ' capEnvN hvf hbp' hbind (allocJp_wf hwD fid) (hAD.of_vars rfl)
      simp only [List.nil_append] at h1 h2
      subst h1 h2
      obtain ⟨hjps, hnu⟩ := bpFold_jps ps _ _ hbp' hvf
      have hbump := resolveArgs_bump _ _ hr
      have hn' : NoUnit ctx' := hn.of_vars (by rw [hbump.1])
      refine c4_resolveArgs_sim _ args.toList ctx argIds ctx' wrap vs env hr hargs hA hw ?_
      intro env' _ hm
      subst hjid
      refine .jmp (argVals := vs) (by rw [stripWorldArgs_noUnit hn']; exact hm) hfN h3 ?_
      have hJB := JPOK_jp hwD hJD hE0
      exact ih n' ctxBody lnB ctx2 env'' _ (kk + 1) hcfB hlB h5 (hnu (hnD.of_vars rfl)) h4
        (JPOK_ctx hjps hJB)
  | _ =>
    intro _ _ _ _ _ _ _ hs
    simp_all [CF, cfValue, slValue]

/-- `ingest_sound` on the control fragment `CF` (straight-line code, `jp`, `jmp`) for world-free
    declarations (`eraseWorld` is the identity), with C1's `bindL?` entry hypothesis. -/
theorem ingest_sound_CF {lp : LProg} {progN : ProgEnv} {d : Lean.Compiler.LCNF.Decl .impure}
    {pkgPfx : String} {callees : List (Lean.Name × CalleeInfo)} {dN : LNIR0.Decl}
    (hlow : lowerImpureDecl d pkgPfx 16384 callees = .ok dN)
    {code : Lean.Compiler.LCNF.Code .impure} (hcode : d.value = .code code) (hCF : CF code = true)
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
  obtain ⟨-, hnu⟩ := bpFold_jps _ _ _ hb hnv
  simp only [List.nil_append] at h1
  simp only at h1 h2
  subst h1 h2
  have hJ : JPOK 0 ctx1 [] [] := fun _ _ _ _ h2 => by simp at h2
  exact ⟨env', h3, sim_cf hev _ _ _ _ _ [] 0 hCF hc h5 (hnu (fun e he => by simp at he)) h4 hJ⟩

/-! ## Witness: a join point and a jump are in `CF` -/

def cfWitness : Lean.Compiler.LCNF.Code .impure :=
  .jp (.mk ⟨`j⟩ `j #[⟨⟨`p⟩, `p, .const `Obj [], false⟩] (.const `Obj []) (.return ⟨`p⟩))
    (.let ⟨⟨`x⟩, `x, .const `Obj [], .erased⟩ (.jmp ⟨`j⟩ #[.fvar ⟨`x⟩]))

theorem cfWitness_CF : CF cfWitness = true := by decide

end LeanNative.Proofs.Ingest
