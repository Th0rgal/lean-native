import LeanNative.Proofs.Lowering.LowerTreeD

/-!
# Track B: Join-Point Register Freshness & Ghost-Substitution Bridge (`LowerJPSubst`)

`LowerFresh.RegBelow` tracks `varReg` (`"v..."`) and `tmpReg` (`"t..."`), whereas join-point entry
blocks also bind `jpPhiReg u p` (`"jphi<u>_<p>"`).

Rather than duplicating `LowerStep`, `LowerOps`, `LowerDiv`, or `LowerGuard`, this file proves:
1. Injectivity and disjointness of `jpPhiReg` (`'j'`) and `jpLabel` (`'j'`) against `varReg` (`'v'`),
   `tmpReg` (`'t'`), `blkLabel` (`'b'`), and `"entry"` (`'e'`).
2. `EnvLLJ`, extending `EnvLL` to `OpOldJ st.nextTmp st.nextJpUid`.
3. The ghost-substitution commutation bridge (`ghostSt σ st`), which replaces `'j'`-prefixed
   register operands in `st.varOps` with their `.constInt` values in `σ`. Because `lowerPrimOp`
   (for `opOK`) and `lowerGuardCond` (for `gSimple`) treat input `Operand`s opaquely and write only
   fresh `varReg`/`tmpReg` registers, `op_step` and `guard_sim` lift directly to `EnvLLJ`.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

/-! ## 1. `jpPhiReg` and `jpLabel` injectivity & disjointness -/

theorem jpPhiReg_toList (u p : Nat) :
    (jpPhiReg u p).toList = 'j' :: 'p' :: 'h' :: 'i' :: (natDigits u ++ '_' :: natDigits p) := by
  simp [jpPhiReg, ppInt_toList]

theorem jpPhiReg_inj {u p u' p' : Nat} (h : jpPhiReg u p = jpPhiReg u' p') : u = u' ∧ p = p' := by
  have := congrArg String.toList h
  rw [jpPhiReg_toList, jpPhiReg_toList] at this
  simp only [List.cons.injEq, true_and] at this
  have hs := split_us (natDigits_no_us u) (natDigits_no_us u') this
  exact ⟨natDigits_inj hs.1, natDigits_inj hs.2⟩

theorem varReg_ne_jpPhiReg (v k u p : Nat) : varReg v k ≠ jpPhiReg u p := by
  intro h
  have := congrArg (fun s => s.toList.head?) h
  simp [varReg, jpPhiReg] at this

theorem tmpReg_ne_jpPhiReg (k u p : Nat) : tmpReg k ≠ jpPhiReg u p := by
  intro h
  have := congrArg (fun s => s.toList.head?) h
  simp [tmpReg, jpPhiReg] at this

theorem jpLabel_inj {a b : Nat} (h : jpLabel a = jpLabel b) : a = b := by
  have := congrArg String.toList h
  simp [jpLabel, ppInt_toList] at this
  exact natDigits_inj this

theorem entry_ne_jpLabel (u : Nat) : "entry" ≠ jpLabel u := by
  intro h
  have := congrArg (fun s => s.toList.head?) h
  simp [jpLabel] at this

theorem blkLabel_ne_jpLabel (n u : Nat) : blkLabel n ≠ jpLabel u := by
  intro h
  have := congrArg (fun s => s.toList.head?) h
  simp [blkLabel, jpLabel] at this

theorem regBelow_head_ne_j {nt : Nat} {r : RegName} (h : RegBelow nt r) :
    r.toList.head? ≠ some 'j' := by
  rcases h with ⟨v, k, -, rfl⟩ | ⟨k, -, rfl⟩ <;> simp [varReg, tmpReg]

theorem jpPhiReg_head_eq_j (u p : Nat) : (jpPhiReg u p).toList.head? = some 'j' := by
  simp [jpPhiReg]

/-! ## 2. Extended register bound (`RegBelowJ`, `OpOldJ`, `EnvLLJ`) -/

/-- A register allocated below temporary counter `nt` or join-point counter `nj`. -/
def RegBelowJ (nt nj : Nat) (r : RegName) : Prop :=
  RegBelow nt r ∨ ∃ u p, u < nj ∧ r = jpPhiReg u p

theorem varReg_freshJ {nt nj r} (h : RegBelowJ nt nj r) (d : Nat) : varReg d nt ≠ r := by
  rcases h with hr | ⟨u, p, -, rfl⟩
  · exact varReg_fresh hr d
  · exact varReg_ne_jpPhiReg d nt u p

theorem tmpReg_freshJ {nt nj r} (h : RegBelowJ nt nj r) : tmpReg nt ≠ r := by
  rcases h with hr | ⟨u, p, -, rfl⟩
  · exact tmpReg_fresh hr
  · exact tmpReg_ne_jpPhiReg nt u p

theorem jpPhiReg_freshJ {nt nj r} (h : RegBelowJ nt nj r) (p : Nat) : jpPhiReg nj p ≠ r := by
  rcases h with hr | ⟨u, q, hu, rfl⟩
  · rcases hr with ⟨v, k, -, rfl⟩ | ⟨k, -, rfl⟩
    · exact fun e => varReg_ne_jpPhiReg v k nj p e.symm
    · exact fun e => tmpReg_ne_jpPhiReg k nj p e.symm
  · intro e
    have := (jpPhiReg_inj e).1
    omega

/-- An operand is a constant or a register in `RegBelowJ nt nj`. -/
def OpOldJ (nt nj : Nat) (op : Operand) : Prop :=
  (∃ r, op = .reg r ∧ RegBelowJ nt nj r) ∨ (∃ w b, op = .constInt w b)

theorem OpOld.toJ {nt : Nat} {op : Operand} (nj : Nat) (h : OpOld nt op) : OpOldJ nt nj op := by
  rcases h with ⟨r, rfl, hr⟩ | hc
  · exact Or.inl ⟨r, rfl, Or.inl hr⟩
  · exact Or.inr hc

theorem OpOldJ.mono {nt nt' nj nj' op} (h : OpOldJ nt nj op) (ht : nt ≤ nt') (hj : nj ≤ nj') :
    OpOldJ nt' nj' op := by
  rcases h with ⟨r, rfl, hr⟩ | hc
  · rcases hr with hr0 | ⟨u, p, hu, rfl⟩
    · exact Or.inl ⟨r, rfl, Or.inl (hr0.mono ht)⟩
    · exact Or.inl ⟨_, rfl, Or.inr ⟨u, p, by omega, rfl⟩⟩
  · exact Or.inr hc

theorem evalTypedOperand_of_opOldJ {nt nj op} (σ : ExecState) (ty : LLVMType) (h : OpOldJ nt nj op) :
    evalTypedOperand σ ty op = evalOperand σ op := by
  rcases h with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩ <;> rfl

theorem evalOperand_prevJ {nt nj op} (σ : ExecState) (p : Option BlockLabel) (hop : OpOldJ nt nj op) :
    evalOperand { σ with prevBlock := p } op = evalOperand σ op := by
  rcases hop with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩ <;> rfl

theorem evalOperand_memJ {nt nj op} (σ : ExecState) (m : ByteMem) (hop : OpOldJ nt nj op) :
    evalOperand { σ with mem := m } op = evalOperand σ op := by
  rcases hop with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩ <;> rfl

theorem evalOperand_bindReg_oldJ {nt nj op dst lv} (σ : ExecState) (hop : OpOldJ nt nj op)
    (hd : ∀ r, RegBelowJ nt nj r → dst ≠ r) : evalOperand (bindReg σ dst lv) op = evalOperand σ op := by
  rcases hop with ⟨r, rfl, hr⟩ | ⟨w, b, rfl⟩
  · have := hd r hr
    have hb : (r == dst) = false := Bool.eq_false_iff.2 (fun h => this (eq_of_beq h).symm)
    simp [evalOperand, lookupReg, bindReg, List.lookup, hb]
  · rfl

/-- The environment invariant extended with join-point `phi` registers. -/
def EnvLLJ (st : LowerState) (env : VarEnv) (σ : ExecState) : Prop :=
  ∀ x ty op, st.lookupVar? x = some (ty, op) →
    ∃ v, env.lookup? x = some v ∧ ValLL ty v (evalOperand σ op) ∧ ValNorm v ∧
      OpOldJ st.nextTmp st.nextJpUid op

theorem EnvLL.toJ {st env σ} (h : EnvLL st env σ) : EnvLLJ st env σ := by
  intro x ty op hx
  obtain ⟨v, h1, h2, h3, h4⟩ := h x ty op hx
  exact ⟨v, h1, h2, h3, h4.toJ st.nextJpUid⟩

theorem EnvLLJ.congr {st st' env σ} (hE : EnvLLJ st env σ) (ht : st'.varTys = st.varTys)
    (ho : st'.varOps = st.varOps) (hnt : st.nextTmp ≤ st'.nextTmp)
    (hnj : st.nextJpUid ≤ st'.nextJpUid) : EnvLLJ st' env σ := by
  intro x ty op h
  have : st'.lookupVar? x = st.lookupVar? x := by simp [LowerState.lookupVar?, ht, ho]
  obtain ⟨v, h1, h2, h3, h4⟩ := hE x ty op (this ▸ h)
  exact ⟨v, h1, h2, h3, h4.mono hnt hnj⟩

theorem EnvLLJ.prev {st env σ} (p : Option BlockLabel) (hE : EnvLLJ st env σ) :
    EnvLLJ st env { σ with prevBlock := p } := by
  intro x ty op h
  obtain ⟨v, h1, h2, h3, h4⟩ := hE x ty op h
  exact ⟨v, h1, by rw [evalOperand_prevJ σ p h4]; exact h2, h3, h4⟩

theorem EnvLLJ.bindConst {st env σ d ty v op} (hE : EnvLLJ st env σ) (hv : ValLL ty v (evalOperand σ op))
    (hn : ValNorm v) (hc : ∃ w b, op = .constInt w b) : EnvLLJ (st.bindVar d ty op) (env.bind d v) σ := by
  intro x ty' op' h
  rw [lookupVar_bindVar] at h
  by_cases hx : x = d
  · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v, by simp [lookup_bind, hx], hv, hn, Or.inr hc⟩
  · simp only [hx, ite_false] at h
    obtain ⟨v', h1, h2, h3, h4⟩ := hE x ty' op' h
    exact ⟨v', by simp [lookup_bind, hx, h1], h2, h3, h4⟩

theorem EnvLLJ.bindFresh {st env σ d ty v lv} (hE : EnvLLJ st env σ) (hv : ValLL ty v lv)
    (hn : ValNorm v) :
    EnvLLJ ((st.freshVarReg d).2.bindVar d ty (.reg (varReg d st.nextTmp))) (env.bind d v)
      (bindReg σ (varReg d st.nextTmp) lv) := by
  intro x ty' op h
  rw [lookupVar_bindVar] at h
  by_cases hx : x = d
  · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨v, by simp [lookup_bind, hx], ?_, hn,
      Or.inl ⟨_, rfl, Or.inl (Or.inl ⟨d, st.nextTmp, by show st.nextTmp < st.nextTmp + 1; omega, rfl⟩)⟩⟩
    simpa [evalOperand, lookupReg, bindReg, List.lookup] using hv
  · simp only [hx, ite_false, lookupVar_freshVarReg] at h
    obtain ⟨v', h1, h2, h3, h4⟩ := hE x ty' op h
    refine ⟨v', by simp [lookup_bind, hx, h1], ?_, h3,
      h4.mono (by show st.nextTmp ≤ st.nextTmp + 1; omega) (Nat.le_refl _)⟩
    rw [evalOperand_bindReg_oldJ σ h4 (fun r hr => varReg_freshJ hr d)]
    exact h2

theorem EnvLLJ.frameTmp {st env σ nt'} {lv : LLVMVal} (hE : EnvLLJ st env σ) (hnt : st.nextTmp ≤ nt') :
    EnvLLJ st env (bindReg σ (tmpReg nt') lv) := by
  intro x ty op h
  obtain ⟨v, h1, h2, h3, h4⟩ := hE x ty op h
  refine ⟨v, h1, ?_, h3, h4⟩
  rw [evalOperand_bindReg_oldJ σ (h4.mono hnt (Nat.le_refl _)) (fun r hr => tmpReg_freshJ hr)]
  exact h2

theorem call_envJ {st st1 : LowerState} {env σ d ty v lv mem'} (hE : EnvLLJ st env σ)
    (h1 : st1.nextTmp = st.nextTmp + 1) (hJ : st1.nextJpUid = st.nextJpUid)
    (hT : st1.varTys = st.varTys) (hO : st1.varOps = st.varOps)
    (hv : ValLL ty v lv) (hn : ValNorm v) :
    EnvLLJ (st1.bindVar d ty (.reg (varReg d st.nextTmp))) (env.bind d v)
      (bindReg { σ with mem := mem' } (varReg d st.nextTmp) lv) := by
  have hEm : EnvLLJ st env { σ with mem := mem' } := by
    intro x t op h
    obtain ⟨w, e1, e2, e3, e4⟩ := hE x t op h
    exact ⟨w, e1, by rw [evalOperand_memJ σ mem' e4]; exact e2, e3, e4⟩
  exact (EnvLLJ.bindFresh (d := d) hEm hv hn).congr
    (by simp [LowerState.bindVar, LowerState.freshVarReg, hT])
    (by simp [LowerState.bindVar, LowerState.freshVarReg, hO])
    (by simp [LowerState.bindVar, LowerState.freshVarReg, h1])
    (by simp [LowerState.bindVar, LowerState.freshVarReg, hJ])

theorem args_relJ {st env σ tp} (hE : EnvLLJ st env σ) (hV : VarTy st tp) :
    ∀ (args : List VarId) vals argPairs,
      args.mapM env.lookup? = some vals → args.mapM (argPairOf st) = some argPairs →
      ∃ tys, TysLL tys vals (argPairs.map fun p => evalTypedOperand σ p.1 p.2) ∧
        argPairs.map (·.1) = tys.map llvmTypeOfLNIR ∧ ∀ t ∈ tys, tp t = true
  | [], vals, argPairs, h1, h2 => by
    simp at h1 h2
    subst h1
    subst h2
    exact ⟨[], trivial, rfl, by simp⟩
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
            obtain ⟨tys, ht, he, hT⟩ := args_relJ hE hV rest vs ps hvs hps
            simp only [argPairOf, bind, Option.bind] at hp
            cases hl : st.lookupVar? a with
            | none => simp [hl] at hp
            | some q =>
              obtain ⟨vTy, op⟩ := q
              simp [hl] at hp; subst hp
              obtain ⟨v', e1, e2, e3, e4⟩ := hE a vTy op hl
              rw [hv] at e1; cases e1
              refine ⟨vTy :: tys, ⟨?_, e3, ht⟩, by simp [he], fun t ht' => ?_⟩
              · dsimp only; rw [evalTypedOperand_of_opOldJ σ _ e4]; exact e2
              · simp at ht'; rcases ht' with rfl | ht'
                · exact hV a _ _ hl
                · exact hT t ht'

/-! ## 3. Ghost-substitution bridge (`EnvLLJ → EnvLL`) -/

/-- Replace `'j'`-prefixed register operands with their `.constInt` values in `σ`. -/
def ghostOp (σ : ExecState) : Operand → Operand
  | .reg r =>
    if r.toList.head? == some 'j' then
      match evalOperand σ (.reg r) with
      | .bits w bv => .constInt w bv
      | _ => .constInt .i8 0
    else .reg r
  | op => op

/-- Apply `ghostOp σ` to `st.varOps`. -/
def ghostSt (σ : ExecState) (st : LowerState) : LowerState :=
  { st with varOps := st.varOps.map fun (x, op) => (x, ghostOp σ op) }

theorem ghostOp_nonJ (σ : ExecState) {r : RegName} (h : r.toList.head? ≠ some 'j') :
    ghostOp σ (.reg r) = .reg r := by
  have hb : (r.toList.head? == some 'j') = false := Bool.eq_false_iff.2 (fun e => h (eq_of_beq e))
  simp [ghostOp, hb]

theorem ghostOp_varReg (σ : ExecState) (d k : Nat) :
    ghostOp σ (.reg (varReg d k)) = .reg (varReg d k) :=
  ghostOp_nonJ σ (by simp [varReg])

theorem ghostOp_tmpReg (σ : ExecState) (k : Nat) :
    ghostOp σ (.reg (tmpReg k)) = .reg (tmpReg k) :=
  ghostOp_nonJ σ (by simp [tmpReg])

theorem ghostOp_constInt (σ : ExecState) (w : IntWidth) (b : BitVec w.bits) :
    ghostOp σ (.constInt w b) = .constInt w b := rfl

theorem valLL_isBits {ty v lv} (h : ValLL ty v lv) : ∃ w bv, lv = .bits w bv := by
  cases ty with
  | scalar s => obtain ⟨a, rfl, h2⟩ := valLL_scalar h; exact ⟨_, _, h2⟩
  | unit => cases v <;> simp [ValLL] at h; exact ⟨_, _, h⟩
  | obj => simp [ValLL] at h

theorem ghostOp_opOld {nt nj op} (σ : ExecState) (h : OpOldJ nt nj op) :
    OpOld nt (ghostOp σ op) := by
  rcases h with ⟨r, rfl, hr⟩ | ⟨w, b, rfl⟩
  · rcases hr with hr0 | ⟨u, p, -, rfl⟩
    · rw [ghostOp_nonJ σ (regBelow_head_ne_j hr0)]
      exact Or.inl ⟨r, rfl, hr0⟩
    · simp only [ghostOp, jpPhiReg_head_eq_j, beq_self_eq_true, ite_true]
      split <;> exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inr ⟨w, b, rfl⟩

/-- States `σ` and `τ` agree on every `'j'`-prefixed register. -/
def SameJ (σ τ : ExecState) : Prop :=
  ∀ r, r.toList.head? = some 'j' → lookupReg τ r = lookupReg σ r

theorem SameJ.bind_nonJ {σ τ : ExecState} {dst : RegName} (lv : LLVMVal)
    (hs : SameJ σ τ) (hd : dst.toList.head? ≠ some 'j') : SameJ σ (bindReg τ dst lv) := by
  intro r hr
  have hne : r ≠ dst := fun e => hd (e ▸ hr)
  have hb : (r == dst) = false := Bool.eq_false_iff.2 (fun e => hne (eq_of_beq e))
  have h := hs r hr
  simp only [lookupReg] at h ⊢
  simp [bindReg, List.lookup, hb, h]

theorem evalOperand_ghostOp {nt nj op} {σ τ : ExecState}
    (hop : OpOldJ nt nj op) (hbits : ∃ w bv, evalOperand σ op = .bits w bv) (hs : SameJ σ τ) :
    evalOperand τ (ghostOp σ op) = evalOperand τ op := by
  rcases hop with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩
  · by_cases hj : r.toList.head? = some 'j'
    · obtain ⟨w, bv, hev⟩ := hbits
      have hb : (r.toList.head? == some 'j') = true := beq_iff_eq.2 hj
      have hτ : evalOperand τ (.reg r) = .bits w bv := by
        simp only [evalOperand, hs r hj] at hev ⊢; exact hev
      unfold ghostOp
      simp only [hb, ite_true, hev]
      exact hτ.symm
    · rw [ghostOp_nonJ σ hj]
  · rfl

theorem evalTypedOperand_ghostOp {nt nj op} {σ τ : ExecState} (ty : LLVMType)
    (hop : OpOldJ nt nj op) (hbits : ∃ w bv, evalOperand σ op = .bits w bv) (hs : SameJ σ τ) :
    evalTypedOperand τ ty (ghostOp σ op) = evalTypedOperand τ ty op := by
  rw [evalTypedOperand_of_opOldJ τ ty ((ghostOp_opOld σ hop).toJ 0),
      evalTypedOperand_of_opOldJ τ ty hop,
      evalOperand_ghostOp hop hbits hs]

private theorem find_map_snd {α β γ} (p : α → Bool) (f : β → γ) :
    ∀ l : List (α × β), (l.map fun (a, b) => (a, f b)).find? (fun x => p x.1) =
      (l.find? (fun x => p x.1)).map fun (a, b) => (a, f b)
  | [] => rfl
  | (a, b) :: t => by
    by_cases hp : p a = true
    · simp [List.find?, hp]
    · simp [List.find?, hp, find_map_snd p f t]

theorem lookupVar_ghostSt (σ : ExecState) (st : LowerState) (x : VarId) :
    (ghostSt σ st).lookupVar? x = (st.lookupVar? x).map fun (ty, op) => (ty, ghostOp σ op) := by
  unfold LowerState.lookupVar? ghostSt
  rw [find_map_snd (· == x) (ghostOp σ) st.varOps]
  cases st.varTys.find? (·.1 == x) <;> cases st.varOps.find? (·.1 == x) <;> rfl

theorem ghostSt_freshTmp (σ : ExecState) (st : LowerState) :
    (ghostSt σ st).freshTmp = ((st.freshTmp).1, ghostSt σ (st.freshTmp).2) := rfl

theorem ghostSt_freshVarReg (σ : ExecState) (st : LowerState) (d : VarId) :
    (ghostSt σ st).freshVarReg d = ((st.freshVarReg d).1, ghostSt σ (st.freshVarReg d).2) := rfl

theorem ghostSt_bindVar (σ : ExecState) (st : LowerState) (d : VarId) (ty : LNIRType) (op : Operand) :
    (ghostSt σ st).bindVar d ty (ghostOp σ op) = ghostSt σ (st.bindVar d ty op) := rfl

theorem envLL_ghostSt {st env σ} (hE : EnvLLJ st env σ) : EnvLL (ghostSt σ st) env σ := by
  intro x ty gop hx
  rw [lookupVar_ghostSt] at hx
  cases h : st.lookupVar? x with
  | none => simp [h] at hx
  | some p =>
    obtain ⟨ty0, op⟩ := p
    simp [h] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨v, h1, h2, h3, h4⟩ := hE x _ op h
    refine ⟨v, h1, ?_, h3, ghostOp_opOld σ h4⟩
    rw [evalOperand_ghostOp h4 (valLL_isBits h2) (fun _ _ => rfl)]
    exact h2

/-- Map `f` over operands of the scalar instructions emitted by `lowerPrimOp`/`lowerGuardCond`. -/
def mapScalarInstrOps (f : Operand → Operand) : LLVMInstr → LLVMInstr
  | .add d fl w a b => .add d fl w (f a) (f b)
  | .sub d fl w a b => .sub d fl w (f a) (f b)
  | .mul d fl w a b => .mul d fl w (f a) (f b)
  | .udiv d ex w a b => .udiv d ex w (f a) (f b)
  | .urem d w a b => .urem d w (f a) (f b)
  | .shl d fl w a b => .shl d fl w (f a) (f b)
  | .lshr d ex w a b => .lshr d ex w (f a) (f b)
  | .and_ d w a b => .and_ d w (f a) (f b)
  | .or_ d w a b => .or_ d w (f a) (f b)
  | .xor d w a b => .xor d w (f a) (f b)
  | .icmp d pr ty a b => .icmp d pr ty (f a) (f b)
  | .select d c ty a b => .select d c ty (f a) (f b)
  | .zext d t1 a t2 => .zext d t1 (f a) t2
  | i => i

/-- Predicate asserting an operand evaluates identically under `ghostOp σ` whenever `SameJ σ τ`. -/
def GhostInv (σ : ExecState) (op : Operand) : Prop :=
  ∀ τ ty, SameJ σ τ →
    evalOperand τ (ghostOp σ op) = evalOperand τ op ∧
    evalTypedOperand τ ty (ghostOp σ op) = evalTypedOperand τ ty op

theorem ghostInv_of_envLLJ {st env σ x ty op} (hE : EnvLLJ st env σ)
    (hx : st.lookupVar? x = some (ty, op)) : GhostInv σ op := by
  obtain ⟨v, -, h2, -, h4⟩ := hE x ty op hx
  intro τ lty hs
  exact ⟨evalOperand_ghostOp h4 (valLL_isBits h2) hs,
         evalTypedOperand_ghostOp lty h4 (valLL_isBits h2) hs⟩

theorem ghostInv_constInt (σ : ExecState) (w : IntWidth) (b : BitVec w.bits) :
    GhostInv σ (.constInt w b) := fun _ _ _ => ⟨rfl, rfl⟩

theorem ghostInv_tmpReg (σ : ExecState) (k : Nat) :
    GhostInv σ (.reg (tmpReg k)) := by
  intro τ ty _
  rw [ghostOp_tmpReg]
  exact ⟨rfl, rfl⟩

theorem ghostInv_varReg (σ : ExecState) (d k : Nat) :
    GhostInv σ (.reg (varReg d k)) := by
  intro τ ty _
  rw [ghostOp_varReg]
  exact ⟨rfl, rfl⟩

/-- Whether `i` is one of the 13 scalar instructions with non-`'j'` destination and `GhostInv` operands. -/
def ScalarInstrInv (σ : ExecState) : LLVMInstr → Prop
  | .add d _ _ a b | .sub d _ _ a b | .mul d _ _ a b
  | .udiv d _ _ a b | .urem d _ a b
  | .shl d _ _ a b | .lshr d _ _ a b
  | .and_ d _ a b | .or_ d _ a b | .xor d _ a b
  | .icmp d _ _ a b => d.toList.head? ≠ some 'j' ∧ GhostInv σ a ∧ GhostInv σ b
  | .select d c _ a b => d.toList.head? ≠ some 'j' ∧ GhostInv σ c ∧ GhostInv σ a ∧ GhostInv σ b
  | .zext d _ a _ => d.toList.head? ≠ some 'j' ∧ GhostInv σ a
  | _ => False

theorem stepInstrBy_mapScalar {R : RunCall} {σ τ : ExecState} {i : LLVMInstr}
    (hi : ScalarInstrInv σ i) (hs : SameJ σ τ) :
    stepInstrBy R τ (mapScalarInstrOps (ghostOp σ) i) = stepInstrBy R τ i ∧
    ∀ τ', stepInstrBy R τ i = .inr τ' → SameJ σ τ' := by
  cases i <;> try (simp [ScalarInstrInv] at hi)
  case add d fl w a b | sub d fl w a b | mul d fl w a b
     | and_ d w a b | or_ d w a b | xor d w a b =>
    obtain ⟨hd, ha, hb⟩ := hi
    have ea := (ha τ (.int w) hs).1
    have eb := (hb τ (.int w) hs).1
    refine ⟨by simp [mapScalarInstrOps, stepInstrBy, ea, eb], ?_⟩
    intro τ' hst
    simp only [stepInstrBy, binResult] at hst
    repeat' (split at hst)
    all_goals (cases hst; try exact hs.bind_nonJ _ hd)
  case udiv d ex w a b | urem d w a b =>
    obtain ⟨hd, ha, hb⟩ := hi
    have ea := (ha τ (.int w) hs).1
    have eb := (hb τ (.int w) hs).1
    refine ⟨by simp [mapScalarInstrOps, stepInstrBy, ea, eb], ?_⟩
    intro τ' hst
    simp only [stepInstrBy, divOrRem] at hst
    repeat' (split at hst)
    all_goals (cases hst; try exact hs.bind_nonJ _ hd)
  case shl d fl w a b | lshr d ex w a b =>
    obtain ⟨hd, ha, hb⟩ := hi
    have ea := (ha τ (.int w) hs).1
    have eb := (hb τ (.int w) hs).1
    refine ⟨by simp [mapScalarInstrOps, stepInstrBy, ea, eb], ?_⟩
    intro τ' hst
    simp only [stepInstrBy, shiftResult] at hst
    repeat' (split at hst)
    all_goals (cases hst; try exact hs.bind_nonJ _ hd)
  case icmp d pr ty a b =>
    obtain ⟨hd, ha, hb⟩ := hi
    have ea := (ha τ ty hs).1
    have eb := (hb τ ty hs).1
    refine ⟨by simp [mapScalarInstrOps, stepInstrBy, ea, eb], ?_⟩
    intro τ' hst
    simp only [stepInstrBy] at hst
    repeat' (split at hst)
    all_goals (cases hst; try exact hs.bind_nonJ _ hd)
  case select d c ty a b =>
    obtain ⟨hd, -, ha, hb⟩ := hi
    have ea := (ha τ ty hs).2
    have eb := (hb τ ty hs).2
    refine ⟨by simp [mapScalarInstrOps, stepInstrBy, ea, eb], ?_⟩
    intro τ' hst
    simp only [stepInstrBy] at hst
    repeat' (split at hst)
    all_goals (cases hst; try exact hs.bind_nonJ _ hd)
  case zext d t1 a t2 =>
    obtain ⟨hd, ha⟩ := hi
    have ea := (ha τ (.int t1) hs).1
    refine ⟨by simp [mapScalarInstrOps, stepInstrBy, ea], ?_⟩
    intro τ' hst
    simp only [stepInstrBy] at hst
    repeat' (split at hst)
    all_goals (cases hst; try exact hs.bind_nonJ _ hd)

theorem execInstrsBy_mapScalar {R : RunCall} {σ : ExecState} :
    ∀ (ins : List LLVMInstr) (τ : ExecState),
      (∀ i ∈ ins, ScalarInstrInv σ i) → SameJ σ τ →
      execInstrsBy R τ (ins.map (mapScalarInstrOps (ghostOp σ))) = execInstrsBy R τ ins ∧
      ∀ τ', execInstrsBy R τ ins = .inr τ' → SameJ σ τ'
  | [], τ, _, hs => ⟨rfl, fun _ h => by cases h; exact hs⟩
  | i :: rest, τ, hi, hs => by
    obtain ⟨heq, hs1⟩ := stepInstrBy_mapScalar (R := R) (hi i (by simp)) hs
    simp only [List.map_cons, execInstrsBy, heq]
    cases hst : stepInstrBy R τ i with
    | inl o => exact ⟨rfl, fun _ h => by cases h⟩
    | inr τ1 =>
      exact execInstrsBy_mapScalar rest τ1 (fun j hj => hi j (by simp [hj])) (hs1 τ1 hst)

/-- Lift `EnvLL (ghostSt σ st1) env1 σ'` back to `EnvLLJ st1 env1 σ'` once `SameJ σ σ'` holds
    and every operand in `st1.varOps` is either from `st` (`EnvLLJ st _ σ`) or a fresh non-`'j'` reg/const. -/
theorem unghost_envLLJ {st1 : LowerState} {env1 : VarEnv} {σ σ' : ExecState}
    (hEg : EnvLL (ghostSt σ st1) env1 σ')
    (hs : SameJ σ σ')
    (hops : ∀ x ty op, st1.lookupVar? x = some (ty, op) →
      OpOldJ st1.nextTmp st1.nextJpUid op ∧
      ((∃ w bv, evalOperand σ op = .bits w bv) ∨ ghostOp σ op = op)) :
    EnvLLJ st1 env1 σ' := by
  intro x ty op hx
  have hxg : (ghostSt σ st1).lookupVar? x = some (ty, ghostOp σ op) := by
    rw [lookupVar_ghostSt, hx]; rfl
  obtain ⟨v, h1, h2, h3, -⟩ := hEg x ty (ghostOp σ op) hxg
  obtain ⟨hold, hkind⟩ := hops x ty op hx
  refine ⟨v, h1, ?_, h3, hold⟩
  rcases hkind with hbits | hid
  · rw [← evalOperand_ghostOp hold hbits hs]; exact h2
  · rw [hid] at h2; exact h2

/-! ## 4. Commutation of `lowerPrimOp` (`opOK`) and `lowerGuardCond` (`gSimple`) with `ghostSt` -/

theorem op_stepJ {st d ty op args ins st1} (hok : opOK op args = true)
    (hl : lowerPrimOp st d ty op args = some (ins, st1)) :
    st.nextTmp ≤ st1.nextTmp ∧ st1.blocks = st.blocks ∧ st1.allJps = st.allJps ∧
    st1.localSigs = st.localSigs ∧ st1.externSigs = st.externSigs ∧
    st1.activeJps = st.activeJps ∧ st1.nextBlk = st.nextBlk ∧ st1.nextJpUid = st.nextJpUid ∧
    ∀ (R : RunCall) env σ h vals v, EnvLLJ st env σ → args.mapM env.lookup? = some vals →
      evalPrimOp op vals h = some v → ∃ σ', execInstrsBy R σ ins = .inr σ' ∧ EnvLLJ st1 (env.bind d v) σ' := by
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := op_step hok hl
  have hpres : st1.activeJps = st.activeJps ∧ st1.nextBlk = st.nextBlk ∧ st1.nextJpUid = st.nextJpUid := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · cases op <;> simp [opOK] at hok
    · cases op <;> simp [opOK] at hok
      case not =>
        cases ha : st.lookupVar? a <;> simp [lowerPrimOp, ha, LowerState.freshVarReg, LowerState.bindVar] at hl
        obtain ⟨-, -, rfl⟩ := hl; exact ⟨rfl, rfl, rfl⟩
      case copy =>
        cases ha : st.lookupVar? a <;> simp [lowerPrimOp, ha, LowerState.bindVar] at hl
        obtain ⟨-, -, rfl⟩ := hl; exact ⟨rfl, rfl, rfl⟩
      case zext =>
        cases ha : st.lookupVar? a <;> simp [lowerPrimOp, ha, LowerState.freshVarReg, LowerState.bindVar] at hl
        obtain ⟨-, hl⟩ := hl
        split at hl
        · simp at hl
          obtain ⟨-, rfl⟩ := hl
          exact ⟨rfl, rfl, rfl⟩
        · split at hl <;> simp at hl
          obtain ⟨-, rfl⟩ := hl
          exact ⟨rfl, rfl, rfl⟩
    · cases op <;> simp [opOK, isBin] at hok
      case add | sub | mul | band | bor | bxor =>
        obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerPrimOp_bin rfl hl
        exact ⟨rfl, rfl, rfl⟩
      case shl | lshr =>
        cases ha : st.lookupVar? a <;> cases hb : st.lookupVar? b <;>
          simp [lowerPrimOp, ha, hb, emitSafeShift, LowerState.freshTmp, LowerState.bindVar] at hl
        obtain ⟨-, -, rfl⟩ := hl; exact ⟨rfl, rfl, rfl⟩
      case udiv | urem =>
        cases ha : st.lookupVar? a <;> cases hb : st.lookupVar? b <;>
          simp [lowerPrimOp, ha, hb, emitSafeDivRem, LowerState.freshTmp, LowerState.bindVar] at hl
        obtain ⟨-, -, rfl⟩ := hl; exact ⟨rfl, rfl, rfl⟩
      case eq | ne | ult | ule =>
        cases ha : st.lookupVar? a <;> cases hb : st.lookupVar? b <;>
          simp [lowerPrimOp, ha, hb, emitCmpToTy] at hl
        obtain ⟨-, hl⟩ := hl
        split at hl <;> simp [LowerState.freshTmp, LowerState.bindVar] at hl
        obtain ⟨-, rfl⟩ := hl; exact ⟨rfl, rfl, rfl⟩
    · cases op <;> simp [opOK] at hok
  refine ⟨s1, s2, s3, s4, s5, hpres.1, hpres.2.1, hpres.2.2, ?_⟩
  intro R env σ h vals v hE hargs hev
  -- Commute `lowerPrimOp` with `ghostSt σ`:
  have hcomm : lowerPrimOp (ghostSt σ st) d ty op args =
      some (ins.map (mapScalarInstrOps (ghostOp σ)), ghostSt σ st1) ∧
      (∀ i ∈ ins, ScalarInstrInv σ i) ∧
      (∀ x ty' op', st1.lookupVar? x = some (ty', op') →
        OpOldJ st1.nextTmp st1.nextJpUid op' ∧
        ((∃ w bv, evalOperand σ op' = .bits w bv) ∨ ghostOp σ op' = op')) := by
    have baseOps : ∀ nt' nj', st.nextTmp ≤ nt' → st.nextJpUid ≤ nj' →
        ∀ x ty' op', st.lookupVar? x = some (ty', op') →
          OpOldJ nt' nj' op' ∧ ((∃ w bv, evalOperand σ op' = .bits w bv) ∨ ghostOp σ op' = op') := by
      intro nt' nj' hnt hnj x ty' op' hx
      obtain ⟨vx, -, hvl, -, hold⟩ := hE x ty' op' hx
      exact ⟨hold.mono hnt hnj, Or.inl (valLL_isBits hvl)⟩
    have bindNonJ : ∀ (stA : LowerState) (r : RegName),
        stA.varTys = st.varTys → stA.varOps = st.varOps →
        st.nextTmp ≤ stA.nextTmp → stA.nextJpUid = st.nextJpUid →
        RegBelow stA.nextTmp r →
        ∀ x ty' op', (stA.bindVar d ty (.reg r)).lookupVar? x = some (ty', op') →
          OpOldJ (stA.bindVar d ty (.reg r)).nextTmp (stA.bindVar d ty (.reg r)).nextJpUid op' ∧
          ((∃ w bv, evalOperand σ op' = .bits w bv) ∨ ghostOp σ op' = op') := by
      intro stA r hvt hvo hnt hnj hr x ty' op' hx
      rw [lookupVar_bindVar] at hx
      by_cases hxd : x = d
      · simp [hxd] at hx; obtain ⟨rfl, rfl⟩ := hx
        exact ⟨Or.inl ⟨r, rfl, Or.inl hr⟩, Or.inr (ghostOp_nonJ σ (regBelow_head_ne_j hr))⟩
      · simp [hxd] at hx
        have hx0 : st.lookupVar? x = some (ty', op') := by
          simpa [LowerState.lookupVar?, hvt, hvo] using hx
        exact baseOps _ _ hnt (by simp [LowerState.bindVar, hnj]) x ty' op' hx0
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · cases op <;> simp [opOK] at hok
    · cases op <;> simp [opOK] at hok
      case not s =>
        cases ha : st.lookupVar? a with
        | none => simp [lowerPrimOp, ha] at hl
        | some pa =>
          obtain ⟨tA, oa⟩ := pa
          simp [lowerPrimOp, ha, LowerState.freshVarReg] at hl
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hl
          refine ⟨?_, ?_, bindNonJ (st.freshVarReg d).2 (varReg d st.nextTmp) rfl rfl (Nat.le_succ _) rfl
            (Or.inl ⟨d, st.nextTmp, Nat.lt_succ_self _, rfl⟩)⟩
          · simp [lowerPrimOp, lookupVar_ghostSt, ha, ← ghostSt_bindVar,
              ghostOp_varReg, ghostOp_constInt, mapScalarInstrOps, LowerState.freshVarReg]; simp [ghostSt]
          · intro i hi; simp at hi; subst hi
            exact ⟨by simp [varReg], ghostInv_of_envLLJ hE ha, ghostInv_constInt _ _ _⟩
      case copy =>
        cases ha : st.lookupVar? a with
        | none => simp [lowerPrimOp, ha] at hl
        | some pa =>
          obtain ⟨tA, oa⟩ := pa
          simp [lowerPrimOp, ha] at hl
          obtain ⟨rfl, rfl, rfl⟩ := hl
          refine ⟨by simp [lowerPrimOp, lookupVar_ghostSt, ha, ghostSt_bindVar],
            by simp, ?_⟩
          intro x ty' op' hx
          rw [lookupVar_bindVar] at hx
          by_cases hxd : x = d
          · simp [hxd] at hx; obtain ⟨rfl, rfl⟩ := hx
            exact baseOps _ _ (Nat.le_refl _) (Nat.le_refl _) a _ oa ha
          · simp [hxd] at hx
            exact baseOps _ _ (Nat.le_refl _) (Nat.le_refl _) x ty' op' hx
      case zext s1 s2 =>
        cases ha : st.lookupVar? a with
        | none => simp [lowerPrimOp, ha] at hl
        | some pa =>
          obtain ⟨tA, oa⟩ := pa
          simp [lowerPrimOp, ha, LowerState.freshVarReg] at hl
          obtain ⟨⟨⟨rfl, rfl⟩, hle⟩, hl⟩ := hl
          split at hl
          · rename_i hw; simp at hl; obtain ⟨rfl, rfl⟩ := hl
            refine ⟨by simp [lowerPrimOp, lookupVar_ghostSt, ha, hle, hw, ghostSt_bindVar],
              by simp, ?_⟩
            intro x ty' op' hx
            rw [lookupVar_bindVar] at hx
            by_cases hxd : x = d
            · simp [hxd] at hx; obtain ⟨rfl, rfl⟩ := hx
              exact baseOps _ _ (Nat.le_refl _) (Nat.le_refl _) a _ oa ha
            · simp [hxd] at hx
              exact baseOps _ _ (Nat.le_refl _) (Nat.le_refl _) x ty' op' hx
          · rename_i hnw
            split at hl <;> simp at hl
            rename_i hlt; obtain ⟨rfl, rfl⟩ := hl
            refine ⟨?_, ?_, bindNonJ (st.freshVarReg d).2 (varReg d st.nextTmp) rfl rfl (Nat.le_succ _) rfl
              (Or.inl ⟨d, st.nextTmp, Nat.lt_succ_self _, rfl⟩)⟩
            · simp [lowerPrimOp, lookupVar_ghostSt, ha, hle, hnw, hlt,
                ← ghostSt_bindVar, ghostOp_varReg, mapScalarInstrOps, LowerState.freshVarReg]; simp [ghostSt]
            · intro i hi; simp at hi; subst hi
              exact ⟨by simp [varReg], ghostInv_of_envLLJ hE ha⟩
    · cases op <;> simp [opOK, isBin] at hok
      case add s | sub s | mul s | band s | bor s | bxor s =>
        cases ha : st.lookupVar? a with
        | none => simp [lowerPrimOp, ha] at hl
        | some pa =>
          cases hb : st.lookupVar? b with
          | none => simp [lowerPrimOp, ha, hb] at hl
          | some pb =>
            obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
            simp [lowerPrimOp, ha, hb, LowerState.freshVarReg] at hl
            obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
            refine ⟨?_, ?_, bindNonJ (st.freshVarReg d).2 (varReg d st.nextTmp) rfl rfl (Nat.le_succ _) rfl
              (Or.inl ⟨d, st.nextTmp, Nat.lt_succ_self _, rfl⟩)⟩
            · simp [lowerPrimOp, lookupVar_ghostSt, ha, hb,
                ← ghostSt_bindVar, ghostOp_varReg, mapScalarInstrOps, LowerState.freshVarReg]; simp [ghostSt]
            · intro i hi; simp at hi; subst hi
              exact ⟨by simp [varReg], ghostInv_of_envLLJ hE ha, ghostInv_of_envLLJ hE hb⟩
      case shl s | lshr s =>
        cases ha : st.lookupVar? a with
        | none => simp [lowerPrimOp, ha] at hl
        | some pa =>
          cases hb : st.lookupVar? b with
          | none => simp [lowerPrimOp, ha, hb] at hl
          | some pb =>
            obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
            simp [lowerPrimOp, ha, hb, emitSafeShift, LowerState.freshTmp] at hl
            obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
            refine ⟨?_, ?_, bindNonJ _ (tmpReg (st.nextTmp + 1)) rfl rfl (by show st.nextTmp ≤ st.nextTmp + 1 + 1; omega) rfl
              (Or.inr ⟨st.nextTmp + 1, by show st.nextTmp + 1 < st.nextTmp + 1 + 1; omega, rfl⟩)⟩
            · simp [lowerPrimOp, lookupVar_ghostSt, ha, hb, emitSafeShift,
                ← ghostSt_bindVar, ghostOp_tmpReg, ghostOp_constInt, mapScalarInstrOps, LowerState.freshTmp]; simp [ghostSt]
            · intro i hi; simp at hi
              rcases hi with rfl | rfl
              · exact ⟨by simp [tmpReg], ghostInv_of_envLLJ hE hb, ghostInv_constInt _ _ _⟩
              · exact ⟨by simp [tmpReg], ghostInv_of_envLLJ hE ha, ghostInv_tmpReg _ _⟩
      case udiv s | urem s =>
        cases ha : st.lookupVar? a with
        | none => simp [lowerPrimOp, ha] at hl
        | some pa =>
          cases hb : st.lookupVar? b with
          | none => simp [lowerPrimOp, ha, hb] at hl
          | some pb =>
            obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
            simp [lowerPrimOp, ha, hb, emitSafeDivRem, LowerState.freshTmp] at hl
            obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
            refine ⟨?_, ?_, bindNonJ _ (tmpReg (st.nextTmp + 1 + 1 + 1)) rfl rfl
              (by show st.nextTmp ≤ st.nextTmp + 1 + 1 + 1 + 1; omega) rfl
              (Or.inr ⟨st.nextTmp + 1 + 1 + 1, by show st.nextTmp + 1 + 1 + 1 < st.nextTmp + 1 + 1 + 1 + 1; omega, rfl⟩)⟩
            · simp [lowerPrimOp, lookupVar_ghostSt, ha, hb, emitSafeDivRem,
                ← ghostSt_bindVar, ghostOp_tmpReg, ghostOp_constInt, mapScalarInstrOps, LowerState.freshTmp]; simp [ghostSt]
            · intro i hi; simp at hi
              rcases hi with rfl | rfl | rfl | rfl
              · exact ⟨by simp [tmpReg], ghostInv_of_envLLJ hE hb, ghostInv_constInt _ _ _⟩
              · exact ⟨by simp [tmpReg], ghostInv_tmpReg _ _, ghostInv_constInt _ _ _, ghostInv_of_envLLJ hE hb⟩
              · exact ⟨by simp [tmpReg], ghostInv_of_envLLJ hE ha, ghostInv_tmpReg _ _⟩
              · exact ⟨by simp [tmpReg], ghostInv_tmpReg _ _,
                  by first | exact ghostInv_constInt _ _ _ | exact ghostInv_of_envLLJ hE ha,
                  ghostInv_tmpReg _ _⟩
      case eq s | ne s | ult s | ule s =>
        cases ha : st.lookupVar? a with
        | none => simp [lowerPrimOp, ha] at hl
        | some pa =>
          cases hb : st.lookupVar? b with
          | none => simp [lowerPrimOp, ha, hb] at hl
          | some pb =>
            obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
            simp [lowerPrimOp, ha, hb, emitCmpToTy] at hl
            obtain ⟨⟨rfl, rfl⟩, hl⟩ := hl
            split at hl <;> simp [LowerState.freshTmp] at hl
            obtain ⟨rfl, rfl⟩ := hl
            refine ⟨?_, ?_, bindNonJ _ (tmpReg st.nextTmp) rfl rfl (Nat.le_succ _) rfl
              (Or.inr ⟨st.nextTmp, Nat.lt_succ_self _, rfl⟩)⟩
            · simp [lowerPrimOp, lookupVar_ghostSt, ha, hb, emitCmpToTy,
                ← ghostSt_bindVar, ghostOp_tmpReg, mapScalarInstrOps, LowerState.freshTmp]; simp [ghostSt]
            · intro i hi; simp at hi; subst hi
              exact ⟨by simp [tmpReg], ghostInv_of_envLLJ hE ha, ghostInv_of_envLLJ hE hb⟩
    · cases op <;> simp [opOK] at hok
  obtain ⟨hlg, hinsInv, hops1⟩ := hcomm
  obtain ⟨-, -, -, -, -, hstG⟩ := op_step hok hlg
  obtain ⟨σ', hxG, hEg'⟩ := hstG R env σ h vals v (envLL_ghostSt hE) hargs hev
  obtain ⟨heqX, hs'⟩ := execInstrsBy_mapScalar (R := R) ins σ hinsInv (fun _ _ => rfl)
  rw [heqX] at hxG
  exact ⟨σ', hxG, unghost_envLLJ hEg' (hs' σ' hxG) hops1⟩

theorem guard_simJ {R st g cop ins st1 env h b σ} (hg : gSimple g = true)
    (hl : lowerGuardCond st g = some (cop, ins, st1)) (hE : EnvLLJ st env σ)
    (he : evalGuard g env h = some b) :
    ∃ σc, execInstrsBy R σ ins = .inr σc ∧ evalOperand σc cop = .bits .i1 (if b then 1#1 else 0#1) ∧
      EnvLLJ st1 env σc ∧ st1 = { st with nextTmp := st1.nextTmp } := by
  have hcomm : lowerGuardCond (ghostSt σ st) g =
      some (cop, ins.map (mapScalarInstrOps (ghostOp σ)), ghostSt σ st1) ∧
      (∀ i ∈ ins, ScalarInstrInv σ i) := by
    cases g <;> try (simp [gSimple] at hg)
    case constBool c =>
      simp [lowerGuardCond] at hl; obtain ⟨rfl, rfl, rfl⟩ := hl
      exact ⟨by simp [lowerGuardCond], by simp⟩
    case wordEq s a b' | wordUlt s a b' =>
      cases ha : st.lookupVar? a with
      | none => simp [lowerGuardCond, ha] at hl
      | some pa =>
        cases hb : st.lookupVar? b' with
        | none => simp [lowerGuardCond, ha, hb] at hl
        | some pb =>
          obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
          simp [lowerGuardCond, ha, hb, LowerState.freshTmp] at hl
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := hl
          refine ⟨by simp [lowerGuardCond, lookupVar_ghostSt, ha, hb,
            mapScalarInstrOps, LowerState.freshTmp]; simp [ghostSt], ?_⟩
          intro i hi; simp at hi; subst hi
          exact ⟨by simp [tmpReg], ghostInv_of_envLLJ hE ha, ghostInv_of_envLLJ hE hb⟩
    case nonZero s a =>
      cases ha : st.lookupVar? a with
      | none => simp [lowerGuardCond, ha] at hl
      | some pa =>
        obtain ⟨tA, oa⟩ := pa
        simp [lowerGuardCond, ha, LowerState.freshTmp] at hl
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
        refine ⟨by simp [lowerGuardCond, lookupVar_ghostSt, ha,
          ghostOp_constInt, mapScalarInstrOps, LowerState.freshTmp]; simp [ghostSt], ?_⟩
        intro i hi; simp at hi; subst hi
        exact ⟨by simp [tmpReg], ghostInv_of_envLLJ hE ha, ghostInv_constInt _ _ _⟩
  obtain ⟨hlg, hinsInv⟩ := hcomm
  obtain ⟨σc, hxG, hco, hEg1, _⟩ := guard_sim (R := R) hg hlg (envLL_ghostSt hE) he
  obtain ⟨hs1, hn1⟩ := guard_struct hg hl
  obtain ⟨heqX, hsc⟩ := execInstrsBy_mapScalar (R := R) ins σ hinsInv (fun _ _ => rfl)
  rw [heqX] at hxG
  refine ⟨σc, hxG, hco, ?_, hs1⟩
  refine unghost_envLLJ hEg1 (hsc σc hxG) ?_
  intro x ty' op' hx1
  have hx0 : st.lookupVar? x = some (ty', op') := by rw [hs1] at hx1; exact hx1
  obtain ⟨vx, -, hvl, -, hold⟩ := hE x ty' op' hx0
  exact ⟨hold.mono hn1 (by rw [hs1]; exact Nat.le_refl _), Or.inl (valLL_isBits hvl)⟩

end LeanNative.Proofs.Lowering.LowerSim
