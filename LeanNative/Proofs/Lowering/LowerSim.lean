import LeanNative.Backend.LLVMLower

/-!
# Track B: block shape of `lowerCodeCFG` on the scalar fragment

This is the structural backbone of the lowering simulation (`/workspace/trackB-plan.md`, step 1).

`lfCode` is the checked scalar fragment. It has no heap operations, no `imm` literals, no
`lean_native_rt_*` calls, scalar `cases` with a non-empty list of word alternatives, and guards
without shims. So lowered fragment code never reaches a runtime shim. That matters because
those are `ub` under the frozen `extOracle`.

The main theorem `lowerCodeCFG_shape` says the following. When `lowerCodeCFG` lowers fragment
code from block `lbl` with pending `phis`/`acc`, it appends exactly one block labelled `lbl`.
That block's body extends `acc`, and the remaining blocks after it are labelled `blkLabel n`
with `n` drawn from the fresh range `[st.nextBlk, st'.nextBlk)`.

The proof is a joint induction on fuel with the `emitScalarAlts` `let rec` (`emitScalarAlts_shape`).
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower


def Pres (st st' : LowerState) : Prop := st'.blocks = st.blocks ∧ st'.nextBlk = st.nextBlk

namespace LowerState
@[simp] theorem freshTmp_blocks (st : LowerState) : st.freshTmp.2.blocks = st.blocks := rfl
@[simp] theorem freshTmp_nextBlk (st : LowerState) : st.freshTmp.2.nextBlk = st.nextBlk := rfl
@[simp] theorem freshVarReg_blocks (st : LowerState) v : (st.freshVarReg v).2.blocks = st.blocks := rfl
@[simp] theorem freshVarReg_nextBlk (st : LowerState) v : (st.freshVarReg v).2.nextBlk = st.nextBlk := rfl
@[simp] theorem bindVar_blocks (st : LowerState) v t o : (st.bindVar v t o).blocks = st.blocks := rfl
@[simp] theorem bindVar_nextBlk (st : LowerState) v t o : (st.bindVar v t o).nextBlk = st.nextBlk := rfl
@[simp] theorem needExtern_blocks (st : LowerState) s : (st.needExtern s).blocks = st.blocks := by
  unfold LowerState.needExtern; split <;> rfl
@[simp] theorem needExtern_nextBlk (st : LowerState) s : (st.needExtern s).nextBlk = st.nextBlk := by
  unfold LowerState.needExtern; split <;> rfl
end LowerState

theorem emitSafeDivRem_pres (st : LowerState) a b s l r : Pres st (emitSafeDivRem st a b s l r).2.2 := by
  cases a <;> cases b <;> cases s <;> exact ⟨rfl, rfl⟩
@[simp] theorem emitSafeDivRem_blocks (st : LowerState) a b s l r :
    (emitSafeDivRem st a b s l r).2.2.blocks = st.blocks := (emitSafeDivRem_pres st a b s l r).1
@[simp] theorem emitSafeDivRem_nextBlk (st : LowerState) a b s l r :
    (emitSafeDivRem st a b s l r).2.2.nextBlk = st.nextBlk := (emitSafeDivRem_pres st a b s l r).2
@[simp] theorem emitSafeShift_blocks (st : LowerState) k s l r :
    (emitSafeShift st k s l r).2.2.blocks = st.blocks := rfl
@[simp] theorem emitSafeShift_nextBlk (st : LowerState) k s l r :
    (emitSafeShift st k s l r).2.2.nextBlk = st.nextBlk := rfl
theorem emitSafeShift_pres (st : LowerState) k s l r : Pres st (emitSafeShift st k s l r).2.2 := ⟨rfl, rfl⟩
theorem emitCmpToTy_pres {st : LowerState} {p s t l r x} (h : emitCmpToTy st p s t l r = some x) :
    Pres st x.2.2 := by
  unfold emitCmpToTy at h; split at h <;> simp at h; subst h; exact ⟨rfl, rfl⟩

theorem emitRtCall_pres {st : LowerState} {d r sym args x} (h : emitRtCall st d r sym args = some x) :
    Pres st x.2 := by
  unfold emitRtCall at h; split at h <;> simp at h; subst h; simp [Pres]

theorem lowerPrimOp_pres {st d t op args ins st'} (h : lowerPrimOp st d t op args = some (ins, st')) :
    Pres st st' := by
  unfold lowerPrimOp at h
  split at h <;>
  (try simp only [bind, Option.bind] at h) <;>
  (repeat' (first | split at h | (dsimp only at h; split at h))) <;>
  (first | (simp at h; done) | skip)
  all_goals (try dsimp only at h)
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
  all_goals (first | (simp [Pres]; done) | (rename_i heq; (first | have := emitCmpToTy_pres heq | have := emitRtCall_pres heq); simp_all [Pres]))

theorem lowerGuardCond_pres : ∀ {st : LowerState} {g x}, lowerGuardCond st g = some x → Pres st x.2.2
  | st, .conj g1 g2, x, h => by
    unfold lowerGuardCond at h
    simp only [bind, Option.bind] at h
    split at h; · simp at h
    rename_i a1 h1
    dsimp only at h
    split at h; · simp at h
    rename_i a2 h2
    have p1 := lowerGuardCond_pres h1; have p2 := lowerGuardCond_pres h2
    simp only [Option.some.injEq] at h; subst h; simp_all [Pres]
  | st, .constBool _, x, h | st, .varTrue _, x, h | st, .wordEq .., x, h | st, .wordUlt .., x, h
  | st, .nonZero .., x, h | st, .hasTag .., x, h | st, .isUniqueObj _, x, h | st, .ptrDisjoint .., x, h => by
    unfold lowerGuardCond at h
    (try simp only [bind, Option.bind] at h) <;>
    (repeat' (first | split at h | (dsimp only at h; split at h))) <;>
    (first | (simp at h; done) | skip)
    all_goals (try dsimp only at h)
    all_goals (simp only [Option.some.injEq] at h; subst h)
    all_goals (first | (simp [Pres]; done) | (rename_i heq; have := emitRtCall_pres heq; simp_all [Pres]))

theorem registerJP_pres {st : LowerState} {i ps b st'} (h : st.registerJP i ps b = some st') :
    Pres st st' := by
  unfold LowerState.registerJP at h; split at h <;> simp at h; subst h; exact ⟨rfl, rfl⟩

theorem recordJump_pres {st : LowerState} {i l as x} (h : st.recordJump i l as = some x) :
    Pres st x.2 := by
  unfold LowerState.recordJump at h
  simp only [bind, Option.bind] at h
  repeat' (first | split at h | (dsimp only at h; split at h))
  all_goals (try simp at h)
  all_goals (subst h; exact ⟨rfl, rfl⟩)

/-! ## The scalar fragment -/

/-- Scalar `PrimOp`s of the fragment (no boxing, projections, tags, sharing tests or `fnAddr`). -/
def lfOp : PrimOp → Bool
  | .copy | .add _ | .sub _ | .mul _ | .udiv _ | .urem _ | .sdiv _ | .srem _ | .band _ | .bor _
  | .bxor _ | .shl _ | .lshr _ | .ashr _ | .eq _ | .ne _ | .ult _ | .ule _ | .slt _ | .sle _
  | .not _ | .neg _ | .zext .. | .sext .. | .trunc .. | .select _ => true
  | _ => false

/-- Guards that lower to `icmp`/`and` only (no `lean_native_rt_*` call). -/
def lfGuard : GuardCond → Bool
  | .constBool _ | .varTrue _ | .wordEq .. | .wordUlt .. | .nonZero .. => true
  | .conj g1 g2 => lfGuard g1 && lfGuard g2
  | .hasTag .. | .isUniqueObj _ | .ptrDisjoint .. => false

mutual
/-- Word-literal alternatives only. -/
def lfAlts : List (Alt Code) → Bool
  | [] => true
  | a :: r => lfAlt a && lfAlts r

def lfAlt : Alt Code → Bool
  | .litAlt (.word _ _) b => lfCode b
  | .litAlt _ _ => false
  | .ctorAlt .. => false

def lfOpt : Option Code → Bool
  | none => true
  | some c => lfCode c

/-- The checked scalar fragment of `LNIR0` code. -/
def lfCode : Code → Bool
  | .letLit _ _ (.word _ _) k => lfCode k
  | .letLit _ _ .unit k => lfCode k
  | .letLit _ _ (.imm _) _ => false
  | .letOp _ _ op _ k => lfOp op && lfCode k
  | .alloc .. => false
  | .reuse .. => false
  | .rcInc .. => false
  | .rcDec .. => false
  | .call _ _ callee _ k => !callee.startsWith "lean_native_rt_" && lfCode k
  | .cases _ alts d => !alts.isEmpty && lfAlts alts && lfOpt d
  | .jp _ _ b k => lfCode b && lfCode k
  | .jmp .. => true
  | .guard c f r => lfGuard c && lfCode f && lfCode r
  | .ret _ => true
  | .unreachable => true
end

/-! ## Block shape -/

/-- Every block of `rest` carries a fresh label `blkLabel n` with `lo ≤ n < hi`. -/
def BlkFresh (lo hi : Nat) (rest : List LLVMBlock) : Prop :=
  ∀ b ∈ rest, ∃ n, b.label = blkLabel n ∧ lo ≤ n ∧ n < hi

/-- Lowering from `st` to `st'` appended one block `lbl` (body extends `acc`) and fresh blocks. -/
def Shape (st st' : LowerState) (lbl : String) (phis : List PhiNode) (acc : List LLVMInstr) : Prop :=
  st.nextBlk ≤ st'.nextBlk ∧ ∃ more t rest,
    st'.blocks = st.blocks ++ ({ label := lbl, phis := phis, body := acc ++ more, term := t } :: rest) ∧
    BlkFresh st.nextBlk st'.nextBlk rest

theorem Shape.addBlock (st : LowerState) lbl phis acc t :
    Shape st (st.addBlock { label := lbl, phis := phis, body := acc, term := t }) lbl phis acc :=
  ⟨Nat.le_refl _, [], t, [], by simp [LowerState.addBlock], fun _ h => by simp at h⟩

theorem Shape.of_pres {st st1 st' : LowerState} {lbl phis acc ins} (hp : Pres st st1)
    (h : Shape st1 st' lbl phis (acc ++ ins)) : Shape st st' lbl phis acc := by
  obtain ⟨hb, hn⟩ := hp
  obtain ⟨hle, more, t, rest, he, hf⟩ := h
  exact ⟨hn ▸ hle, ins ++ more, t, rest, by rw [he, hb, List.append_assoc], hn ▸ hf⟩

/-- Two-way branch: block `lbl` ends in a branch to `blkLabel n` / `blkLabel (n+1)`, lowered next. -/
theorem Shape.branch2 {st s4 s5 s6 st' : LowerState} {lbl phis acc more t k} (hk : st.nextBlk = k)
    (hb4 : s4.blocks = st.blocks ++ [{ label := lbl, phis := phis, body := acc ++ more, term := t }])
    (hn4 : s4.nextBlk = k + 2)
    (h5 : Shape s4 s5 (blkLabel k) [] [])
    (hb6 : s6.blocks = s5.blocks) (hn6 : s6.nextBlk = s5.nextBlk)
    (h6 : Shape s6 st' (blkLabel (k + 1)) [] []) : Shape st st' lbl phis acc := by
  subst hk
  obtain ⟨l5, m5, t5, r5, e5, f5⟩ := h5
  obtain ⟨l6, m6, t6, r6, e6, f6⟩ := h6
  rw [hn6] at l6 f6; rw [hb6, e5, hb4] at e6; rw [hn4] at l5 f5
  refine ⟨by omega, more, t, { label := blkLabel st.nextBlk, phis := [], body := [] ++ m5, term := t5 } ::
    (r5 ++ { label := blkLabel (st.nextBlk + 1), phis := [], body := [] ++ m6, term := t6 } :: r6),
    by rw [e6]; simp, ?_⟩
  intro b hb
  simp only [List.mem_cons, List.mem_append] at hb
  rcases hb with rfl | hb | rfl | hb
  · exact ⟨st.nextBlk, rfl, Nat.le_refl _, by omega⟩
  · obtain ⟨n, h1, h2, h3⟩ := f5 b hb; exact ⟨n, h1, by omega, by omega⟩
  · exact ⟨st.nextBlk + 1, rfl, by omega, by omega⟩
  · obtain ⟨n, h1, h2, h3⟩ := f6 b hb; exact ⟨n, h1, by omega, h3⟩

/-- Motive for `lowerCodeCFG` at fuel `n`. -/
def CFGP (rt : LLVMType) (n : Nat) : Prop :=
  ∀ lbl phis acc st c st', lfCode c = true →
    lowerCodeCFG rt n lbl phis acc st c = some st' → Shape st st' lbl phis acc

/-- Motive for the scalar-`cases` helper `emitScalarAlts` at fuel `n`. -/
def AltsP (rt : LLVMType) (n : Nat) : Prop :=
  ∀ d so sv sop sj s w lbl phis acc st alts st', lfAlts alts = true → lfOpt d = true →
    lowerCodeCFG.emitScalarAlts rt d so sv sop sj s w n lbl phis acc st alts = some st' →
      Shape st st' lbl phis acc

theorem alts_step {rt n} (hc : CFGP rt n) (ha : AltsP rt n) : AltsP rt (n + 1) := by
  intro d so sv sop sj s w lbl phis acc st alts st' hl hd h
  cases alts with
  | nil =>
    cases d with
    | none =>
      rw [lowerCodeCFG.emitScalarAlts.eq_def] at h; dsimp only at h
      simp only [Option.some.injEq] at h; subst h; exact Shape.addBlock ..
    | some c =>
      rw [lowerCodeCFG.emitScalarAlts.eq_def] at h; dsimp only at h
      simp only [lfOpt] at hd; exact (hc _ _ _ _ _ _ hd h :)
  | cons a more =>
    simp only [lfAlts, Bool.and_eq_true] at hl
    obtain ⟨hla, hlm⟩ := hl
    match a, hla with
    | .litAlt (.word s' bv) b, hla =>
      simp only [lfAlt] at hla
      rw [lowerCodeCFG.emitScalarAlts.eq_def] at h; dsimp only at h
      split at h
      · simp only [bind, Option.bind] at h
        split at h; · simp at h
        rename_i x h5
        exact Shape.branch2 (more := _) (s4 := _) rfl rfl rfl (hc _ _ _ _ _ _ hla h5 :) rfl rfl
          (ha _ _ _ _ _ _ _ _ _ _ _ _ _ hlm hd h :)
      · simp at h

theorem emitObjAlts_word {rt d so sv sop sj r1 r2 r3 n lbl phis acc st s bv b more} :
    lowerCodeCFG.emitObjAlts rt d so sv sop sj r1 r2 r3 n lbl phis acc st
      (Alt.litAlt (Lit.word s bv) b :: more) = none := by
  rw [lowerCodeCFG.emitObjAlts.eq_def]; cases n <;> rfl

theorem cfg_step {rt n} (hc : CFGP rt n) (ha : AltsP rt n) : CFGP rt (n + 1) := by
  intro lbl phis acc st c st' hl h
  rw [lowerCodeCFG.eq_def] at h; dsimp only at h
  cases c with
  | ret x =>
    simp only [bind, Option.bind] at h
    repeat' (first | split at h | (dsimp only at h; split at h))
    all_goals (first | (simp at h; done) | skip)
    all_goals (simp only [Option.some.injEq] at h; subst h; exact Shape.addBlock ..)
  | unreachable => simp only [Option.some.injEq] at h; subst h; exact Shape.addBlock ..
  | letLit dst ty lit k =>
    cases lit with
    | word s bv =>
      simp only [lfCode] at hl; dsimp only at h
      split at h; · simp at h
      exact (hc _ _ _ _ _ _ hl h :)
    | unit =>
      simp only [lfCode] at hl; dsimp only at h
      split at h; · simp at h
      exact (hc _ _ _ _ _ _ hl h :)
    | imm _ => simp [lfCode] at hl
  | letOp dst ty op args k =>
    simp only [lfCode, Bool.and_eq_true] at hl
    simp only [bind, Option.bind] at h
    split at h; · simp at h
    rename_i x hx
    try dsimp only at h
    exact Shape.of_pres (lowerPrimOp_pres hx) (hc _ _ _ _ _ _ hl.2 h :)
  | alloc => simp [lfCode] at hl
  | reuse => simp [lfCode] at hl
  | rcInc => simp [lfCode] at hl
  | rcDec => simp [lfCode] at hl
  | call dst ty callee args k =>
    simp only [lfCode, Bool.and_eq_true] at hl
    simp only [bind, Option.bind] at h
    repeat' (first | split at h | (dsimp only at h; split at h))
    all_goals (first | (simp at h; done) | skip)
    all_goals (try dsimp only at h)
    all_goals (first
      | (refine Shape.of_pres ?_ (hc _ _ _ _ _ _ hl.2 h :); simp [Pres]; done)
      | (rename_i heq; refine Shape.of_pres ?_ (hc _ _ _ _ _ _ hl.2 h :)
         have := emitRtCall_pres heq; simp_all [Pres]; done))
  | guard cond fast fb =>
    simp only [lfCode, Bool.and_eq_true] at hl
    simp only [bind, Option.bind] at h
    split at h; · simp at h
    rename_i x hx
    try dsimp only at h
    obtain ⟨hb1, hn1⟩ := lowerGuardCond_pres hx
    try dsimp only at h
    split at h; · simp at h
    rename_i s5 h5
    dsimp only at h
    exact Shape.branch2 (more := x.2.1)
      (t := .condBr x.1 (blkLabel x.2.2.nextBlk) (blkLabel (x.2.2.nextBlk + 1))) hn1.symm (by simp [LowerState.addBlock, LowerState.freshBlk, hb1])
      (by simp [LowerState.addBlock, LowerState.freshBlk]) (hc _ _ _ _ _ _ hl.1.2 h5 :) rfl rfl
      (hc _ _ _ _ _ _ hl.2 h :)
  | jp i ps b k =>
    simp only [lfCode, Bool.and_eq_true] at hl
    simp only [bind, Option.bind] at h
    split at h; · simp at h
    rename_i x hx
    try dsimp only at h
    obtain ⟨hb, hn⟩ := registerJP_pres hx
    have := hc _ _ _ _ _ _ hl.2 h
    simpa [Shape, hb, hn] using this
  | jmp i as =>
    simp only [bind, Option.bind] at h
    split at h; · simp at h
    rename_i x hx
    try dsimp only at h
    obtain ⟨hb, hn⟩ := recordJump_pres hx
    simp only [Option.some.injEq] at h; subst h
    have := Shape.addBlock x.2 lbl phis acc (.br x.1)
    simpa [Shape, hb, hn] using this
  | cases scrut alts d =>
    simp only [lfCode, Bool.and_eq_true] at hl
    obtain ⟨⟨hne, hla⟩, hd⟩ := hl
    simp only [bind, Option.bind] at h
    split at h; · simp at h
    dsimp only at h
    split at h
    · simp at h
    · exact ha _ _ _ _ _ _ _ _ _ _ _ _ _ hla hd h
    · match alts, hne, hla with
      | a :: more, _, hla =>
        simp only [lfAlts, Bool.and_eq_true] at hla
        match a, hla with
        | .litAlt (.word _ _) _, _ =>
          repeat' (first | split at h | (dsimp only at h; split at h))
          all_goals (try simp at h)
          all_goals (rw [emitObjAlts_word] at h; simp at h)

theorem shape_all (rt : LLVMType) : ∀ n, CFGP rt n ∧ AltsP rt n
  | 0 => ⟨fun _ _ _ _ _ _ _ h => by simp [lowerCodeCFG] at h,
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [lowerCodeCFG.emitScalarAlts] at h⟩
  | n + 1 => ⟨cfg_step (shape_all rt n).1 (shape_all rt n).2, alts_step (shape_all rt n).1 (shape_all rt n).2⟩

/-- **Block shape of fragment lowering.** -/
theorem lowerCodeCFG_shape {rt fuel lbl phis acc st c st'} (hl : lfCode c = true)
    (h : lowerCodeCFG rt fuel lbl phis acc st c = some st') : Shape st st' lbl phis acc :=
  (shape_all rt fuel).1 _ _ _ _ _ _ hl h

end LeanNative.Proofs.Lowering.LowerSim
