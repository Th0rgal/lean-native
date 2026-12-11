import LeanNative.Proofs.Lowering.ObjPrim

/-!
# Track B (object lowering 15/n): the environment relation for object code

`EnvLLO φ st env σ` is the analogue of `EnvLL` for code with object variables. Each lowered variable
`x ↦ (ty, op)` has a source value `v` with `VRel φ ty v (evalOperand σ op)`: object values through
`ValRel φ` (the address map of `HeapMemS`), scalars and unit through `ValLL` plus `ValNorm`.
`EnvPtrs env n` bounds every pointer in the source environment by `n`, so that `φ` can be extended
at a fresh allocation (`EnvLLO.extend`).

The structural lemmas (`prev`, `mem`, `congr`, `frameTmp`, `bindTmp`, `bindNew`, `bindFresh`,
`bindOld`, `bindConst`) carry over from `EnvLL`. `envLLO_of_envLL` embeds the scalar invariant
(`ValLL .obj` is `False`, so an `EnvLL` scope has no object variables).
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

/-- Typed value relation: objects through `ValRel φ`, scalars and unit through `ValLL` and `ValNorm`. -/
def VRel (φ : AddrMap) : LNIRType → Val → LLVMVal → Prop
  | .obj, v, lv => ValRel φ v lv
  | .scalar s, v, lv => ValLL (.scalar s) v lv ∧ ValNorm v
  | .unit, v, lv => ValLL .unit v lv ∧ ValNorm v

/-- The environment invariant for code with object variables. -/
def EnvLLO (φ : AddrMap) (st : LowerState) (env : VarEnv) (σ : ExecState) : Prop :=
  ∀ x ty op, st.lookupVar? x = some (ty, op) →
    ∃ v, env.lookup? x = some v ∧ VRel φ ty v (evalOperand σ op) ∧ OpOld st.nextTmp op

/-- Every pointer bound in `env` is below `n`. -/
def EnvPtrs (env : VarEnv) (n : Nat) : Prop := ∀ x c, env.lookup? x = some (.ptr c) → c < n

theorem vrel_of_valLL {φ : AddrMap} {ty : LNIRType} {v : Val} {lv : LLVMVal} (h : ValLL ty v lv)
    (hn : ValNorm v) : VRel φ ty v lv := by
  cases ty with
  | obj => cases v <;> simp [ValLL] at h
  | scalar s => exact ⟨h, hn⟩
  | unit => exact ⟨h, hn⟩

theorem vrel_scalar {φ : AddrMap} {s : ScalarTy} {v : Val} {lv : LLVMVal} (h : VRel φ (.scalar s) v lv) :
    ValLL (.scalar s) v lv ∧ ValNorm v := h

/-- The scalar invariant is the object invariant with no object variables. -/
theorem envLLO_of_envLL {φ : AddrMap} {st : LowerState} {env : VarEnv} {σ : ExecState}
    (hE : EnvLL st env σ) : EnvLLO φ st env σ := by
  intro x ty op h
  obtain ⟨v, h1, h2, h3, h4⟩ := hE x ty op h
  exact ⟨v, h1, vrel_of_valLL h2 h3, h4⟩

theorem EnvLLO.prev {φ st env σ} (p : Option BlockLabel) (hE : EnvLLO φ st env σ) :
    EnvLLO φ st env { σ with prevBlock := p } := by
  intro x ty op h
  obtain ⟨v, h1, h2, h4⟩ := hE x ty op h
  exact ⟨v, h1, by rw [evalOperand_prev σ p h4]; exact h2, h4⟩

theorem EnvLLO.mem {φ st env σ} (m : ByteMem) (hE : EnvLLO φ st env σ) :
    EnvLLO φ st env { σ with mem := m } := by
  intro x ty op h
  obtain ⟨v, h1, h2, h4⟩ := hE x ty op h
  exact ⟨v, h1, by rw [evalOperand_mem σ m h4]; exact h2, h4⟩

theorem EnvLLO.congr {φ st st' env σ} (hE : EnvLLO φ st env σ) (ht : st'.varTys = st.varTys)
    (ho : st'.varOps = st.varOps) (hn : st.nextTmp ≤ st'.nextTmp) : EnvLLO φ st' env σ := by
  intro x ty op h
  have : st'.lookupVar? x = st.lookupVar? x := by simp [LowerState.lookupVar?, ht, ho]
  obtain ⟨v, h1, h2, h4⟩ := hE x ty op (this ▸ h)
  exact ⟨v, h1, h2, h4.mono hn⟩

theorem EnvLLO.frameTmp {φ st env σ m lv} (hE : EnvLLO φ st env σ) (hm : st.nextTmp ≤ m) :
    EnvLLO φ st env (bindReg σ (tmpReg m) lv) := by
  intro x ty op h
  obtain ⟨v, h1, h2, h4⟩ := hE x ty op h
  exact ⟨v, h1, by rw [evalOperand_bindReg_old σ h4 (fun r hr => tmpReg_fresh (hr.mono hm))]; exact h2, h4⟩

theorem EnvLLO.bindTmp {φ st env σ} (lv : LLVMVal) (hE : EnvLLO φ st env σ) :
    EnvLLO φ { st with nextTmp := st.nextTmp + 1 } env (bindReg σ (tmpReg st.nextTmp) lv) :=
  (hE.frameTmp (Nat.le_refl _)).congr rfl rfl (Nat.le_succ _)

/-- Binding `d` to a register allocated below `n`, after steps that leave old operands unchanged. -/
theorem EnvLLO.bindNew {φ st env σ σ' d ty v n r} (hE : EnvLLO φ st env σ) (hn : st.nextTmp ≤ n)
    (hr : RegBelow n r) (hfr : ∀ op, OpOld st.nextTmp op → evalOperand σ' op = evalOperand σ op)
    (hv : VRel φ ty v (evalOperand σ' (.reg r))) :
    EnvLLO φ (({ st with nextTmp := n } : LowerState).bindVar d ty (.reg r)) (env.bind d v) σ' := by
  intro x ty' op h
  rw [lookupVar_bindVar] at h
  by_cases hx : x = d
  · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v, by simp [lookup_bind, hx], hv, Or.inl ⟨r, rfl, hr⟩⟩
  · simp only [hx, ite_false] at h
    obtain ⟨v', h1, h2, h4⟩ := hE x ty' op h
    exact ⟨v', by simp [lookup_bind, hx, h1], by rw [hfr op h4]; exact h2, h4.mono hn⟩

/-- Binding a fresh variable register. -/
theorem EnvLLO.bindFresh {φ st env σ d ty v lv} (hE : EnvLLO φ st env σ) (hv : VRel φ ty v lv) :
    EnvLLO φ ((st.freshVarReg d).2.bindVar d ty (.reg (varReg d st.nextTmp))) (env.bind d v)
      (bindReg σ (varReg d st.nextTmp) lv) := by
  refine hE.bindNew (n := st.nextTmp + 1) (Nat.le_succ _)
    (Or.inl ⟨d, st.nextTmp, Nat.lt_succ_self _, rfl⟩) ?_ ?_
  · intro op hop
    exact evalOperand_bindReg_old σ hop (fun r hr => varReg_fresh hr d)
  · simpa [evalOperand, lookupReg, bindReg, List.lookup] using hv

/-- Binding `d` to an existing old operand. -/
theorem EnvLLO.bindOld {φ st env σ d ty v op} (hE : EnvLLO φ st env σ) (hv : VRel φ ty v (evalOperand σ op))
    (ho : OpOld st.nextTmp op) : EnvLLO φ (st.bindVar d ty op) (env.bind d v) σ := by
  intro x ty' op' h
  rw [lookupVar_bindVar] at h
  by_cases hx : x = d
  · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v, by simp [lookup_bind, hx], hv, ho⟩
  · simp only [hx, ite_false] at h
    obtain ⟨v', h1, h2, h4⟩ := hE x ty' op' h
    exact ⟨v', by simp [lookup_bind, hx, h1], h2, h4⟩

/-- Binding `d` to a constant operand. -/
theorem EnvLLO.bindConst {φ st env σ d ty v op} (hE : EnvLLO φ st env σ) (hv : VRel φ ty v (evalOperand σ op))
    (hc : ∃ w b, op = .constInt w b) : EnvLLO φ (st.bindVar d ty op) (env.bind d v) σ :=
  hE.bindOld hv (Or.inr hc)

/-- Looking up an object variable. -/
theorem EnvLLO.obj {φ st env σ x op} (hE : EnvLLO φ st env σ) (h : st.lookupVar? x = some (.obj, op)) :
    ∃ v, env.lookup? x = some v ∧ ValRel φ v (evalOperand σ op) ∧ OpOld st.nextTmp op :=
  hE x .obj op h

/-- Looking up a scalar variable. -/
theorem EnvLLO.scalar {φ st env σ x s op} (hE : EnvLLO φ st env σ) (h : st.lookupVar? x = some (.scalar s, op)) :
    ∃ v, env.lookup? x = some v ∧ ValLL (.scalar s) v (evalOperand σ op) ∧ ValNorm v ∧ OpOld st.nextTmp op := by
  obtain ⟨v, h1, ⟨h2, h3⟩, h4⟩ := hE x (.scalar s) op h
  exact ⟨v, h1, h2, h3, h4⟩

/-! ## Changing the address map -/

theorem vrel_extend {φ : AddrMap} {n a : Nat} {ty : LNIRType} {v : Val} {lv : LLVMVal}
    (hv : ∀ c, v = .ptr c → c < n) (h : VRel φ ty v lv) : VRel (extendφ φ n a) ty v lv := by
  cases ty with
  | obj => obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, valBits_extend hv hp, rfl⟩
  | scalar s => exact h
  | unit => exact h

/-- Extending `φ` at a fresh address keeps the invariant. -/
theorem EnvLLO.extend {φ st env σ n a} (hE : EnvLLO φ st env σ) (hP : EnvPtrs env n) :
    EnvLLO (extendφ φ n a) st env σ := by
  intro x ty op h
  obtain ⟨v, h1, h2, h4⟩ := hE x ty op h
  exact ⟨v, h1, vrel_extend (fun c hc => hP x c (hc ▸ h1)) h2, h4⟩

theorem EnvPtrs.mono {env : VarEnv} {n m : Nat} (h : EnvPtrs env n) (hnm : n ≤ m) : EnvPtrs env m :=
  fun x c hx => Nat.lt_of_lt_of_le (h x c hx) hnm

theorem EnvPtrs.bind {env : VarEnv} {n : Nat} {d : VarId} {v : Val} (h : EnvPtrs env n)
    (hv : ∀ c, v = .ptr c → c < n) : EnvPtrs (env.bind d v) n := by
  intro x c hx
  rw [lookup_bind] at hx
  by_cases hxd : x = d
  · simp only [hxd, ite_true, Option.some.injEq] at hx
    exact hv c hx
  · simp only [hxd, ite_false] at hx
    exact h x c hx

end LeanNative.Proofs.Lowering.ObjRel
