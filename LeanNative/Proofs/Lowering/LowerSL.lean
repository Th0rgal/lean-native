import LeanNative.Proofs.Lowering.LowerStep
import LeanNative.Proofs.Lowering.LowerFresh

/-!
# Track B: straight-line simulation

`EnvLL` relates the lowering state, the `LNIR0` environment and the `LLVMAst` register file:
every variable that the lowering knows maps to an operand that is a constant or a register
already allocated, and that operand evaluates to the `ValLL` image of a normalized value.
`sl_sim` shows that straight-line scalar code (word and unit literals, the ring and bitwise
binary ops, `ret`) lowers to one block whose body computes the returned value.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

theorem scalarTy_beq_eq (a b : ScalarTy) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

instance : LawfulBEq ScalarTy where
  eq_of_beq {a b} h := by rw [scalarTy_beq_eq] at h; exact of_decide_eq_true h
  rfl {a} := by rw [scalarTy_beq_eq]; exact decide_eq_true rfl

theorem lnirType_beq_eq (a b : LNIRType) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> try rfl
  all_goals (rename_i s t; show (s == t) = _; rw [scalarTy_beq_eq]; simp)

instance : LawfulBEq LNIRType where
  eq_of_beq {a b} h := by rw [lnirType_beq_eq] at h; exact of_decide_eq_true h
  rfl {a} := by rw [lnirType_beq_eq]; exact decide_eq_true rfl

/-- An operand is a constant or a register allocated below `n`. -/
def OpOld (n : Nat) (op : Operand) : Prop :=
  (∃ r, op = .reg r ∧ RegBelow n r) ∨ (∃ w b, op = .constInt w b)

theorem OpOld.mono {n m op} (h : OpOld n op) (hnm : n ≤ m) : OpOld m op := by
  rcases h with ⟨r, rfl, hr⟩ | h
  · exact Or.inl ⟨r, rfl, hr.mono hnm⟩
  · exact Or.inr h

/-- The environment invariant of the simulation. -/
def EnvLL (st : LowerState) (env : VarEnv) (σ : ExecState) : Prop :=
  ∀ x ty op, st.lookupVar? x = some (ty, op) →
    ∃ v, env.lookup? x = some v ∧ ValLL ty v (evalOperand σ op) ∧ ValNorm v ∧ OpOld st.nextTmp op

theorem lookupVar_bindVar (st : LowerState) (d : VarId) (t : LNIRType) (o : Operand) (x : VarId) :
    (st.bindVar d t o).lookupVar? x = if x = d then some (t, o) else st.lookupVar? x := by
  by_cases hx : x = d
  · subst hx; simp [LowerState.bindVar, LowerState.lookupVar?, List.find?]
  · have : (d == x) = false := Bool.eq_false_iff.2 (fun h => hx (eq_of_beq h).symm)
    simp [LowerState.bindVar, LowerState.lookupVar?, List.find?, this, hx]

theorem lookupVar_freshVarReg (st : LowerState) (d x : VarId) :
    (st.freshVarReg d).2.lookupVar? x = st.lookupVar? x := rfl

theorem lookup_bind (env : VarEnv) (d : VarId) (v : Val) (x : VarId) :
    (env.bind d v).lookup? x = if x = d then some v else env.lookup? x := by
  by_cases hx : x = d
  · subst hx; simp [VarEnv.bind, VarEnv.lookup?, List.find?]
  · have : (d == x) = false := Bool.eq_false_iff.2 (fun h => hx (eq_of_beq h).symm)
    simp only [VarEnv.bind, VarEnv.lookup?, List.find?, this, hx, ite_false]
    congr 1
    induction env with
    | nil => rfl
    | cons p t ih =>
      rw [List.filter_cons, List.find?_cons]
      by_cases hp : p.1 = d
      · have hpx : (p.1 == x) = false := by rw [hp]; exact this
        simp [hp, this, ih]
      · have hp' : (p.1 != d) = true := by simpa using hp
        rw [ite_eq_left hp', List.find?_cons, ih]

theorem evalOperand_bindReg_old {n op dst lv} (σ : ExecState) (hop : OpOld n op)
    (hd : ∀ r, RegBelow n r → dst ≠ r) : evalOperand (bindReg σ dst lv) op = evalOperand σ op := by
  rcases hop with ⟨r, rfl, hr⟩ | ⟨w, b, rfl⟩
  · have := hd r hr
    have hb : (r == dst) = false := Bool.eq_false_iff.2 (fun h => this (eq_of_beq h).symm)
    simp [evalOperand, lookupReg, bindReg, List.lookup, hb]
  · rfl

theorem clamp_idem (s : ScalarTy) (a : BitVec 64) : s.clamp (s.clamp a) = s.clamp a := by
  rw [clamp_eq_iff, tr_clamp]

/-- Binding a fresh variable register keeps the invariant. -/
theorem EnvLL.bindFresh {st env σ d ty v lv} (hE : EnvLL st env σ) (hv : ValLL ty v lv) (hn : ValNorm v) :
    EnvLL ((st.freshVarReg d).2.bindVar d ty (.reg (varReg d st.nextTmp))) (env.bind d v)
      (bindReg σ (varReg d st.nextTmp) lv) := by
  intro x ty' op h
  rw [lookupVar_bindVar] at h
  by_cases hx : x = d
  · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨v, by simp [lookup_bind, hx], ?_, hn, Or.inl ⟨_, rfl, Or.inl ⟨d, st.nextTmp, by
      show st.nextTmp < st.nextTmp + 1; omega, rfl⟩⟩⟩
    simpa [evalOperand, lookupReg, bindReg, List.lookup] using hv
  · simp only [hx, ite_false, lookupVar_freshVarReg] at h
    obtain ⟨v', h1, h2, h3, h4⟩ := hE x ty' op h
    refine ⟨v', by simp [lookup_bind, hx, h1], ?_, h3, h4.mono (by
      show st.nextTmp ≤ st.nextTmp + 1; omega)⟩
    rw [evalOperand_bindReg_old σ h4 (fun r hr => varReg_fresh hr d)]
    exact h2

/-! ## Binary operations -/

/-- The ring and bitwise binary ops. -/
def isBin : PrimOp → Bool
  | .add _ | .sub _ | .mul _ | .band _ | .bor _ | .bxor _ => true
  | _ => false

/-- The scalar type of a binary op. -/
def binScalar : PrimOp → ScalarTy
  | .add s | .sub s | .mul s | .band s | .bor s | .bxor s => s
  | _ => .i8

/-- The instruction `lowerPrimOp` emits for a binary op. -/
def binInstr : PrimOp → RegName → IntWidth → Operand → Operand → LLVMInstr
  | .add _, r, w, a, b => .add r .none w a b
  | .sub _, r, w, a, b => .sub r .none w a b
  | .mul _, r, w, a, b => .mul r .none w a b
  | .band _, r, w, a, b => .and_ r w a b
  | .bor _, r, w, a, b => .or_ r w a b
  | _, r, w, a, b => .xor r w a b

theorem lowerPrimOp_bin {st d ty op a b ins st1} (hop : isBin op = true)
    (h : lowerPrimOp st d ty op [a, b] = some (ins, st1)) :
    ∃ oa ob, st.lookupVar? a = some (.scalar (binScalar op), oa) ∧
      st.lookupVar? b = some (.scalar (binScalar op), ob) ∧ ty = .scalar (binScalar op) ∧
      ins = [binInstr op (varReg d st.nextTmp) (intWidthOfScalar (binScalar op)) oa ob] ∧
      st1 = (st.freshVarReg d).2.bindVar d ty (.reg (varReg d st.nextTmp)) := by
  cases op <;> simp [isBin] at hop <;> (
    cases ha : st.lookupVar? a with
    | none => simp [lowerPrimOp, ha] at h
    | some pa =>
      cases hb : st.lookupVar? b with
      | none => simp [lowerPrimOp, ha, hb] at h
      | some pb =>
        obtain ⟨tA, oa⟩ := pa
        obtain ⟨tB, ob⟩ := pb
        simp [lowerPrimOp, ha, hb, LowerState.freshVarReg] at h
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := h
        exact ⟨oa, ob, rfl, rfl, rfl, rfl, rfl⟩)

theorem bin_sim {R σ dst op oa ob a b} (hop : isBin op = true) (h : Heap)
    (ha : OpWord σ (binScalar op) oa a) (hb : OpWord σ (binScalar op) ob b) :
    BinSim op (binInstr op dst (intWidthOfScalar (binScalar op)) oa ob) σ dst (binScalar op) a b R h := by
  cases op <;> simp [isBin] at hop
  · exact add_sim h ha hb
  · exact sub_sim h ha hb
  · exact mul_sim h ha hb
  · exact and_sim h ha hb
  · exact or_sim h ha hb
  · exact xor_sim h ha hb

theorem bin_norm {op s a b c} (hop : isBin op = true) (h : Heap)
    (he : evalPrimOp op [.word s a, .word s b] h = some (.word s c)) : ValNorm (.word s c) := by
  cases op <;> simp [isBin] at hop <;> simp [evalPrimOp] at he <;>
    (obtain ⟨rfl, rfl⟩ := he; exact clamp_idem _ _)

theorem valLL_scalar {s v lv} (h : ValLL (.scalar s) v lv) :
    ∃ a, v = .word s a ∧ lv = .bits (intWidthOfScalar s) (tr s a) := by
  cases v <;> simp [ValLL] at h
  obtain ⟨rfl, h2⟩ := h
  exact ⟨_, rfl, h2⟩

/-! ## The straight-line simulation -/

/-- Binding a variable to a constant keeps the invariant. -/
theorem EnvLL.bindConst {st env σ d ty v op} (hE : EnvLL st env σ) (hv : ValLL ty v (evalOperand σ op))
    (hn : ValNorm v) (hc : ∃ w b, op = .constInt w b) : EnvLL (st.bindVar d ty op) (env.bind d v) σ := by
  intro x ty' op' h
  rw [lookupVar_bindVar] at h
  by_cases hx : x = d
  · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v, by simp [lookup_bind, hx], hv, hn, Or.inr hc⟩
  · simp only [hx, ite_false] at h
    obtain ⟨v', h1, h2, h3, h4⟩ := hE x ty' op' h
    exact ⟨v', by simp [lookup_bind, hx, h1], h2, h3, h4⟩

/-- Straight-line scalar code: word and unit literals, ring and bitwise ops, `ret`. -/
def slCode : Code → Bool
  | .ret _ => true
  | .letLit _ _ (.word _ _) k => slCode k
  | .letLit _ _ .unit k => slCode k
  | .letOp _ _ op [_, _] k => isBin op && slCode k
  | _ => false

/-- Straight-line code lowers to one `ret` block whose body computes a value related to every
    `LNIR0` result. -/
theorem sl_sim (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (J : JPEnv) :
    ∀ fuel lbl phis acc st c st' env h Q σ, slCode c = true →
      lowerCodeCFG rt fuel lbl phis acc st c = some st' → EnvLL st env σ →
      OmniEval prog env J h c Q →
      ∃ more op ty v σ', st'.blocks = st.blocks ++
          [{ label := lbl, phis := phis, body := acc ++ more, term := .ret (some (rt, op)) }] ∧
        execInstrsBy R σ more = .inr σ' ∧ Q v h ∧ ValLL ty v (evalTypedOperand σ' rt op) ∧
        llvmTypeOfLNIR ty = rt ∧ st'.allJps = st.allJps := by
  intro fuel
  induction fuel with
  | zero => intro lbl phis acc st c st' env h Q σ _ hl; simp [lowerCodeCFG] at hl
  | succ n ih =>
    intro lbl phis acc st c st' env h Q σ hc hl hE hO
    cases c
    case ret x =>
      cases hx : st.lookupVar? x with
      | none => simp [lowerCodeCFG, hx] at hl
      | some p =>
        obtain ⟨ty, op⟩ := p
        simp [lowerCodeCFG, hx, LowerState.addBlock] at hl
        obtain ⟨hty, rfl⟩ := hl
        cases hO with
        | ret hv _ hQ =>
          obtain ⟨v', h1, h2, -, h4⟩ := hE x ty op hx
          rw [hv] at h1; cases h1
          refine ⟨[], op, ty, _, σ, by simp, rfl, hQ, ?_, hty, rfl⟩
          rcases h4 with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩ <;> exact h2
    case letLit dst ty lit k =>
      cases lit with
      | word s bv =>
        by_cases hty : ty = .scalar s
        · subst hty
          simp [lowerCodeCFG] at hl
          simp [slCode] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLL.bindConst (d := dst) (ty := .scalar s) (op := constWordOp s bv) (v := evalLit (.word s bv)) hE
              (by simp [evalLit, ValLL, evalOperand, constWordOp, BitVec.ofNat_toNat]) (by simp [evalLit, ValNorm, clamp_idem])
              ⟨_, _, rfl⟩
            exact ih lbl phis acc (st.bindVar _ _ _) k st' _ h Q σ hc hl hE' hk
        · simp [lowerCodeCFG, hty] at hl
      | unit =>
        by_cases hty : ty = .unit
        · subst hty
          simp [lowerCodeCFG] at hl
          simp [slCode] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLL.bindConst (d := dst) (ty := .unit) (op := .constInt .i8 0) (v := evalLit .unit) hE
              (by simp [evalLit, ValLL, evalOperand]) (by simp [evalLit, ValNorm]) ⟨_, _, rfl⟩
            exact ih lbl phis acc (st.bindVar _ _ _) k st' _ h Q σ hc hl hE' hk
        · simp [lowerCodeCFG, hty] at hl
      | imm t => simp [slCode] at hc
    case letOp dst ty op args k =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp [slCode] at hc
      cases hp : lowerPrimOp st dst ty op [a, b] with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        obtain ⟨oa, ob, hla, hlb, rfl, rfl, rfl⟩ := lowerPrimOp_bin hc.1 hp
        obtain ⟨va, hea, hva, -, -⟩ := hE a _ _ hla
        obtain ⟨vb, heb, hvb, -, -⟩ := hE b _ _ hlb
        obtain ⟨a', rfl, hA⟩ := valLL_scalar hva
        obtain ⟨b', rfl, hB⟩ := valLL_scalar hvb
        cases hO with
        | letOp hargs hprim hk =>
          simp [hea, heb] at hargs
          subst hargs
          obtain ⟨c, lv, hev, hstep, hvl⟩ :=
            bin_sim (R := R) (dst := varReg dst st.nextTmp) hc.1 h hA hB
          rw [hev] at hprim; cases hprim
          have hE' := EnvLL.bindFresh (d := dst) hE hvl (bin_norm hc.1 h hev)
          obtain ⟨more, op', ty', v', σ', hb, hx, hQ, hv, ht, hj⟩ := ih lbl phis _ _ k st' _ h Q _ hc.2 hl hE' hk
          refine ⟨binInstr op (varReg dst st.nextTmp) (intWidthOfScalar (binScalar op)) oa ob :: more,
            op', ty', v', σ', ?_, ?_, hQ, hv, ht, hj⟩
          · rw [hb]; simp [LowerState.bindVar, LowerState.freshVarReg]
          · simp [execInstrsBy, hstep, hx]
    all_goals simp [slCode] at hc

/-! ## Whole functions with a straight-line body -/

/-- One iteration of `lowerDeclToFn`'s parameter loop. -/
def paramStep (b : LowerState × List LLVMParam) (p : Param) : LowerState × List LLVMParam :=
  ((b.1.freshVarReg p.id).2.bindVar p.id p.ty (.reg (b.1.freshVarReg p.id).1),
    b.2 ++ [{ name := (b.1.freshVarReg p.id).1, ty := llvmTypeOfLNIR p.ty }])

theorem paramLoop_inv : ∀ (ps : List Param) vals args (st : LowerState) acc env env' σ,
    ArgsLL ps vals args → ArgsNorm vals → EnvLL st env σ → bindParamList ps vals env = some env' →
    ∃ ps' σ', (ps.foldl paramStep (st, acc)).2 = acc ++ ps' ∧ bindArgs σ ps' args = some σ' ∧
      EnvLL (ps.foldl paramStep (st, acc)).1 env' σ' ∧
      (ps.foldl paramStep (st, acc)).1.blocks = st.blocks ∧
      (ps.foldl paramStep (st, acc)).1.allJps = st.allJps
  | [], vals, args, st, acc, env, env', σ, hA, _, hE, hb => by
    cases vals <;> cases args <;> simp [ArgsLL] at hA
    simp [bindParamList] at hb; subst hb
    exact ⟨[], σ, by simp, rfl, hE, rfl, rfl⟩
  | p :: ps, vals, args, st, acc, env, env', σ, hA, hN, hE, hb => by
    cases vals with
    | nil => simp [ArgsLL] at hA
    | cons v vs =>
      cases args with
      | nil => simp [ArgsLL] at hA
      | cons a as =>
        obtain ⟨hv, hA'⟩ := hA
        have hE' := EnvLL.bindFresh (d := p.id) hE hv (hN v (by simp))
        obtain ⟨ps', σ', h1, h2, h3, h4, h5⟩ := paramLoop_inv ps vs as (paramStep (st, acc) p).1 (paramStep (st, acc) p).2 _ env' _
          hA' (fun x hx => hN x (by simp [hx])) hE' hb
        refine ⟨{ name := varReg p.id st.nextTmp, ty := llvmTypeOfLNIR p.ty } :: ps', σ', ?_, ?_, h3, h4, h5⟩
        · simp only [List.foldl_cons]; refine h1.trans ?_; simp [paramStep, LowerState.freshVarReg]
        · simpa [bindArgs] using h2

theorem drain_nil (rt : LLVMType) (n c : Nat) (st : LowerState) (h : st.allJps = []) :
    drainDeferredJPs rt (n + 1) c st = some st := by
  simp [drainDeferredJPs, h]

theorem mapM_some_id (l : List LLVMBlock) : l.mapM (fun b => some b) = some l := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [List.mapM_cons, ih]

theorem attach_nil (st : LowerState) (h : st.allJps = []) : attachJPPhis st = some st.blocks := by
  simp [attachJPPhis, h, mapM_some_id]

/-- A declaration whose body is straight-line scalar code: its lowered function returns a value
    related to every `LNIR0` result, for every normalized argument list. -/
theorem sl_decl_sim {localSigs ext fuel d fn exts vals args env prog h Q} (R : RunCall)
    (mem : ByteMem) (globals : List (GlobalSym × BitVec 64)) (k : Nat)
    (hsl : slCode d.body = true) (hl : lowerDeclToFn localSigs d fuel ext = some (fn, exts))
    (hA : ArgsLL d.params vals args) (hN : ArgsNorm vals)
    (hb : bindParamList d.params vals [] = some env) (hO : OmniEval prog env [] h d.body Q) :
    ∃ entry σ lv mem' v ty, fn.blocks = [entry] ∧ bindArgs { mem := mem, globals := globals } fn.params args = some σ ∧
      execBlockBy R fn (k + 1) σ entry = .returned (some lv) mem' ∧ Q v h ∧ ValLL ty v lv ∧
      llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy := by
  simp only [lowerDeclToFn, List.forIn_pure_yield_eq_foldl] at hl
  split at hl
  · simp at hl
  · have hE0 : EnvLL ({ localSigs := localSigs, externSigs := ext } : LowerState) [] { mem := mem, globals := globals } := by
      intro x ty op hx; simp [LowerState.lookupVar?] at hx
    obtain ⟨ps', σ, h1, h2, h3, h4, h5⟩ := paramLoop_inv d.params vals args
      ({ localSigs := localSigs, externSigs := ext } : LowerState) [] [] env _ hA hN hE0 hb
    have hfold : List.foldl (fun (b : LowerState × List LLVMParam) (a : Param) =>
        ((b.fst.freshVarReg a.id).snd.bindVar a.id a.ty (Operand.reg (b.fst.freshVarReg a.id).fst),
          b.snd ++ [({ name := (b.fst.freshVarReg a.id).fst, ty := llvmTypeOfLNIR a.ty } : LLVMParam)]))
        (({ localSigs := localSigs, externSigs := ext } : LowerState), ([] : List LLVMParam)) d.params =
        d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, []) := rfl
    rw [hfold] at hl
    simp only [pure, bind, Option.bind] at hl
    split at hl
    · simp at hl
    · rename_i st1 hst1
      obtain ⟨more, op, ty, v, σ', hbl, hx, hQ, hv, ht, hj⟩ :=
        sl_sim _ R prog [] fuel "entry" [] [] _ d.body st1 env h Q σ hsl hst1 h3 hO
      have hj0 : st1.allJps = [] := by rw [hj, h5]
      cases fuel with
      | zero => simp [lowerCodeCFG] at hst1
      | succ f =>
        dsimp only at hl
        simp only [drain_nil _ _ _ _ hj0, attach_nil _ hj0, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        rw [h4] at hbl
        refine ⟨{ label := "entry", phis := [], body := more, term := .ret (some (llvmTypeOfLNIR d.retTy, op)) },
          σ, _, σ'.mem, v, ty, by simp [hbl], by simpa [h1] using h2, ?_, hQ, hv, ht⟩
        simp [execBlockBy, evalPhis, commitPhis, hx]

/-- `sl_decl_sim` through `execFn`, with every amount of fuel above zero. -/
theorem sl_execFn {localSigs ext fuel d fn exts vals args env prog h Q} (ll : LLVMModule)
    (mem0 : ByteMem) (globals : List (GlobalSym × BitVec 64)) (k : Nat)
    (hg : initGlobals ll = some (mem0, globals))
    (hsl : slCode d.body = true) (hl : lowerDeclToFn localSigs d fuel ext = some (fn, exts))
    (hA : ArgsLL d.params vals args) (hN : ArgsNorm vals)
    (hb : bindParamList d.params vals [] = some env) (hO : OmniEval prog env [] h d.body Q) :
    ∃ lv v ty, execFn ll fn args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
      llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy := by
  obtain ⟨entry, σ, lv, mem', v, ty, hfb, hbind, hex, hQ, hv, ht⟩ :=
    sl_decl_sim (runCallWith ll (k + 1)) mem0 globals k hsl hl hA hN hb hO
  refine ⟨lv, v, ty, ?_, hQ, hv, ht⟩
  simp [execFn, hg, hfb, hbind, execBlock, hex, calleeResToOutcome]
