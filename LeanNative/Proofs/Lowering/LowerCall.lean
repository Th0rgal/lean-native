import LeanNative.Proofs.Lowering.LowerCases

/-!
# Track B: internal calls, hypothesis form

`lower_call_inv` inverts the lowering of a `call` whose callee is not a runtime shim. `CallSim`
is the contract a call runner `R` must satisfy for the tree simulation to step over a lowered
call: on `ValLL`-related normalized arguments, `R` returns a related normalized result for every
`LNIR0` call result. The tree simulation takes `CallSim` as a hypothesis; discharging it for
`runCallWith` at module level is separate work.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

/-- The lowered operand of one call argument. -/
def argPairOf (st : LowerState) (v : VarId) : Option (LLVMType × Operand) := do
  let (vTy, op) ← st.lookupVar? v
  some (llvmTypeOfLNIR vTy, op)

theorem lower_call_inv {rt n lbl acc st dst ty f args k st'} (hu : (ty != .unit) = true)
    (hf : (!f.startsWith "lean_native_rt_") = true)
    (hl : lowerCodeCFG rt (n + 1) lbl [] acc st (.call dst ty f args k) = some st') :
    ∃ argPairs f' pTys rTy, ∃ st1 : LowerState, args.mapM (argPairOf st) = some argPairs ∧
      (st.localSigs.find? (·.1 == f) = some (f', pTys, rTy) ∨ st.externSigs.find? (·.1 == f) = some (f', pTys, rTy)) ∧
      pTys.map llvmTypeOfLNIR = argPairs.map (·.1) ∧ llvmTypeOfLNIR rTy = llvmTypeOfLNIR ty ∧
      st1.nextTmp = st.nextTmp + 1 ∧ st1.blocks = st.blocks ∧ st1.allJps = st.allJps ∧
      st1.localSigs = st.localSigs ∧ st1.externSigs = st.externSigs ∧ st1.varTys = st.varTys ∧
      st1.varOps = st.varOps ∧ st1.nextBlk = st.nextBlk ∧
      lowerCodeCFG rt n lbl [] (acc ++ [.call (some (varReg dst st.nextTmp)) (llvmTypeOfLNIR ty) f argPairs])
        (st1.bindVar dst ty (.reg (varReg dst st.nextTmp))) k = some st' := by
  simp only [lowerCodeCFG, bind, Option.bind] at hl
  split at hl
  · simp at hl
  rename_i argPairs hap
  simp at hu hf
  simp [hu, hf] at hl
  split at hl
  · rename_i f' pTys rTy hfind
    split at hl
    · rename_i hty
      exact ⟨argPairs, f', pTys, rTy, (st.freshVarReg dst).2, hap, Or.inl hfind, hty.1, hty.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl⟩
    · simp at hl
  · split at hl
    · rename_i f' pTys rTy hfind
      split at hl
      · rename_i hty
        refine ⟨argPairs, f', pTys, rTy, (st.freshVarReg dst).2.needExtern f, hap, Or.inr hfind, hty.1, hty.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hl⟩ <;>
          simp [LowerState.needExtern, LowerState.freshVarReg] <;> split <;> rfl
      · simp at hl
    · simp at hl

/-- Pointwise `ValLL` and `ValNorm` against a list of types. -/
def TysLL : List LNIRType → List Val → List LLVMVal → Prop
  | [], [], [] => True
  | t :: ts, v :: vs, a :: as => ValLL t v a ∧ ValNorm v ∧ TysLL ts vs as
  | _, _, _ => False

/-- The `LNIR0` call semantics, internal or external. -/
def CallSem (prog : ProgEnv) (f : String) (vals : List Val) (h : Heap) (Qmid : Val → Heap → Prop) : Prop :=
  (∃ d env, prog.decls.find? (·.name == f) = some d ∧ bindParamList d.params vals [] = some env ∧
    OmniEval prog env [] h d.body Qmid) ∨
  (prog.decls.find? (·.name == f) = none ∧ prog.extCall f vals h Qmid)

/-- **Call hypothesis.** `R` simulates every call to a callee `f` with `ok f` whose signature is
    in `L`, at argument and result types satisfying `tp`. -/
def CallSim (R : RunCall) (prog : ProgEnv) (tp : LNIRType → Bool) (ok : String → Bool)
    (L : List (String × List LNIRType × LNIRType)) : Prop :=
  ∀ σ r ty f f' pTys rTy tys vals h Qmid lvs, ok f = true → L.find? (·.1 == f) = some (f', pTys, rTy) →
    pTys.map llvmTypeOfLNIR = tys.map llvmTypeOfLNIR → llvmTypeOfLNIR rTy = llvmTypeOfLNIR ty →
    (∀ t ∈ tys, tp t = true) → tp ty = true → TysLL tys vals lvs → CallSem prog f vals h Qmid →
    ∃ lv mem' v, R σ (some r) .ccc (llvmTypeOfLNIR ty) f lvs = .inr (bindReg { σ with mem := mem' } r lv) ∧
      Qmid v h ∧ ValLL ty v lv ∧ ValNorm v

/-- Every variable's type satisfies `tp`. -/
def VarTy (st : LowerState) (tp : LNIRType → Bool) : Prop :=
  ∀ x ty op, st.lookupVar? x = some (ty, op) → tp ty = true

theorem VarTy.congr {st st' : LowerState} {tp} (h : VarTy st tp) (ht : st'.varTys = st.varTys)
    (ho : st'.varOps = st.varOps) : VarTy st' tp := by
  intro x ty op hx
  have : st'.lookupVar? x = st.lookupVar? x := by simp [LowerState.lookupVar?, ht, ho]
  exact h x ty op (this ▸ hx)

theorem VarTy.bind {st : LowerState} {tp d ty o} (h : VarTy st tp) (ht : tp ty = true) :
    VarTy (st.bindVar d ty o) tp := by
  intro x t op hx
  rw [lookupVar_bindVar] at hx
  split at hx
  · cases hx; exact ht
  · exact h x t op hx

theorem CallSim.none (R : RunCall) (prog : ProgEnv) (tp : LNIRType → Bool) (L) :
    CallSim R prog tp (fun _ => false) L := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ h; cases h

theorem args_rel {st env σ tp} (hE : EnvLL st env σ) (hV : VarTy st tp) : ∀ (args : List VarId) vals argPairs,
    args.mapM env.lookup? = some vals → args.mapM (argPairOf st) = some argPairs →
    ∃ tys, TysLL tys vals (argPairs.map fun p => evalTypedOperand σ p.1 p.2) ∧
      argPairs.map (·.1) = tys.map llvmTypeOfLNIR ∧ ∀ t ∈ tys, tp t = true
  | [], vals, argPairs, h1, h2 => by
    simp at h1 h2; subst h1; subst h2; exact ⟨[], trivial, rfl, by simp⟩
  | a :: rest, vals, argPairs, h1, h2 => by
    simp only [List.mapM_cons, bind, Option.bind] at h1 h2
    cases hv : env.lookup? a with
    | none => simp [hv] at h1
    | some v =>
      cases hvs : rest.mapM env.lookup? with
      | none => simp [hv, hvs] at h1
      | some vs =>
        simp [hv, hvs] at h1; subst h1
        cases hp : argPairOf st a with
        | none => simp [hp] at h2
        | some p =>
          cases hps : rest.mapM (argPairOf st) with
          | none => simp [hp, hps] at h2
          | some ps =>
            simp [hp, hps] at h2; subst h2
            obtain ⟨tys, ht, he, hT⟩ := args_rel hE hV rest vs ps hvs hps
            simp only [argPairOf, bind, Option.bind] at hp
            cases hl : st.lookupVar? a with
            | none => simp [hl] at hp
            | some q =>
              obtain ⟨vTy, op⟩ := q
              simp [hl] at hp; subst hp
              obtain ⟨v', e1, e2, e3, e4⟩ := hE a vTy op hl
              rw [hv] at e1; cases e1
              refine ⟨vTy :: tys, ⟨?_, e3, ht⟩, by simp [he], fun t ht' => ?_⟩
              · rcases e4 with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩ <;> exact e2
              · simp at ht'; rcases ht' with rfl | ht'
                · exact hV a _ _ hl
                · exact hT t ht'

theorem evalOperand_mem {n op} (σ : ExecState) (m : ByteMem) (hop : OpOld n op) :
    evalOperand { σ with mem := m } op = evalOperand σ op := by
  rcases hop with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩ <;> rfl

theorem emitCmpToTy_vt {st : LowerState} {p s t l r x} (h : emitCmpToTy st p s t l r = some x) :
    x.2.2.varTys = st.varTys ∧ x.2.2.varOps = st.varOps := by
  unfold emitCmpToTy at h; split at h <;> simp at h; subst h; exact ⟨rfl, rfl⟩

theorem emitRtCall_vt {st : LowerState} {d r sym args x} (h : emitRtCall st d r sym args = some x) :
    x.2.varTys = st.varTys ∧ x.2.varOps = st.varOps := by
  unfold emitRtCall at h; split at h <;> simp at h; subst h; simp [LowerState.needExtern]; split <;> exact ⟨rfl, rfl⟩

theorem emitSafeDivRem_vt (st : LowerState) a b s l r :
    (emitSafeDivRem st a b s l r).2.2.varTys = st.varTys ∧ (emitSafeDivRem st a b s l r).2.2.varOps = st.varOps := by
  cases a <;> cases b <;> cases s <;> exact ⟨rfl, rfl⟩

theorem needExtern_vt (st : LowerState) s : (st.needExtern s).varTys = st.varTys ∧ (st.needExtern s).varOps = st.varOps := by
  unfold LowerState.needExtern; split <;> exact ⟨rfl, rfl⟩

theorem lowerPrimOp_vt {st d t op args ins st'} (hop : opOK op args = true) (h : lowerPrimOp st d t op args = some (ins, st')) :
    ∃ o, st'.varTys = (d, t) :: st.varTys ∧ st'.varOps = (d, o) :: st.varOps := by
  unfold lowerPrimOp at h
  split at h <;>
  (try simp only [bind, Option.bind] at h) <;>
  (repeat' (first | split at h | (dsimp only at h; split at h))) <;>
  (first | (simp at h; done) | skip)
  all_goals (try dsimp only at h)
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
  all_goals (first
    | exact ⟨_, rfl, rfl⟩
    | (simp only [LowerState.bindVar, (emitSafeDivRem_vt _ _ _ _ _ _).1, (emitSafeDivRem_vt _ _ _ _ _ _).2]; exact ⟨_, rfl, rfl⟩)
    | (obtain ⟨h1, h2⟩ := emitCmpToTy_vt (by assumption); simp only [LowerState.bindVar, h1, h2]; exact ⟨_, rfl, rfl⟩)
    | (obtain ⟨h1, h2⟩ := emitRtCall_vt (by assumption); simp only [LowerState.bindVar, h1, h2]; exact ⟨_, rfl, rfl⟩)
    | (simp_all [opOK, isBin])
    | skip)
  all_goals (rename_i heq; obtain ⟨h1, h2⟩ := emitCmpToTy_vt heq; simp [LowerState.bindVar, h1, h2])
