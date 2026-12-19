import LeanNative.Backend.CountdownTarget
import LeanNative.Backend.LLVMAst.Eval
import Std.Data.String.ToNat

/-!
# Countdown word-expression emission is correct (`LeanNative.Proofs.Countdown.Word`)

`emitWord` (the actual generator used by the countdown `template`) is proved correct against
`LLVMAst.execInstrsBy` / `stepInstrBy` for an arbitrary call handler `rc`:

* under any state binding `cd.acc` and `cd.n1` to defined `i64` bits,
* the emitted straight-line code never faults, returns an operand evaluating to the
  `BitVec 64` denotation of the expression (wrapping `add`/`sub`/`mul`, `xor`, and
  `shl` by the amount masked with `63`),
* and the final state differs from the initial one only by prepending fresh `cd.t{k}`
  register bindings: memory, globals, `prevBlock`, and every other register are unchanged.
-/

namespace LeanNative.Countdown

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

/-- The call handler parameter of `stepInstrBy` / `execInstrsBy`. -/
abbrev RunCall :=
  ExecState → Option RegName → CallingConv → LLVMType → GlobalSym → List LLVMVal →
    ExecOutcome ⊕ ExecState

/-- Reference denotation of a word expression on 64-bit words. -/
def WordExpr.denote (acc pred : BitVec 64) : WordExpr → BitVec 64
  | .acc => acc
  | .pred => pred
  | .lit n => n.toBitVec
  | .add a b => denote acc pred a + denote acc pred b
  | .sub a b => denote acc pred a - denote acc pred b
  | .mul a b => denote acc pred a * denote acc pred b
  | .xor a b => denote acc pred a ^^^ denote acc pred b
  | .shl a b => denote acc pred a <<< (denote acc pred b &&& 63#64)

/-! ## Fresh temporary names -/

/-- The register name chosen by `emit` when the code array has size `k`. -/
def tmp (k : Nat) : RegName := s!"cd.t{k}"

theorem tmp_eq (k : Nat) : tmp k = "cd.t" ++ toString k := rfl

theorem tmp_inj {k j : Nat} (h : tmp k = tmp j) : k = j := by
  rw [tmp_eq, tmp_eq] at h
  exact Nat.repr_injective ((String.append_right_inj _).mp h)

theorem cdt_toList : "cd.t".toList = ['c', 'd', '.', 't'] := by rfl
theorem acc_toList : "cd.acc".toList = ['c', 'd', '.', 'a', 'c', 'c'] := by rfl
theorem n1_toList : "cd.n1".toList = ['c', 'd', '.', 'n', '1'] := by rfl

theorem tmp_ne_acc (k : Nat) : tmp k ≠ "cd.acc" := by
  intro h
  have := congrArg String.toList h
  rw [tmp_eq, String.toList_append, cdt_toList, acc_toList] at this
  simp at this

theorem tmp_ne_n1 (k : Nat) : tmp k ≠ "cd.n1" := by
  intro h
  have := congrArg String.toList h
  rw [tmp_eq, String.toList_append, cdt_toList, n1_toList] at this
  simp at this

/-! ## Register-file helpers -/

theorem lookup_append_of_ne {r : RegName} :
    ∀ (extra regs : List (RegName × LLVMVal)), (∀ p ∈ extra, p.1 ≠ r) →
      (extra ++ regs).lookup r = regs.lookup r
  | [], _, _ => rfl
  | (k, v) :: extra, regs, h => by
    have hk : k ≠ r := h (k, v) (by simp)
    have ih := lookup_append_of_ne extra regs (fun p hp => h p (by simp [hp]))
    have hb : (r == k) = false := beq_false_of_ne (fun h => hk h.symm)
    simp [List.lookup, hb, ih]

theorem execInstrsBy_append (rc : RunCall) :
    ∀ (st : ExecState) (l₁ l₂ : List LLVMInstr),
      execInstrsBy rc st (l₁ ++ l₂) =
        match execInstrsBy rc st l₁ with
        | .inl o => .inl o
        | .inr s => execInstrsBy rc s l₂
  | st, [], l₂ => rfl
  | st, i :: l₁, l₂ => by
    simp only [List.cons_append, execInstrsBy]
    cases stepInstrBy rc st i with
    | inl o => rfl
    | inr s => exact execInstrsBy_append rc s l₁ l₂

/-! ## Base lemmas: one per emitted operation, on defined `i64` bits -/

section Base
variable (rc : RunCall) (st : ExecState) (d : RegName) (a b : Operand) (x y : BitVec 64)

theorem step_add (ha : evalOperand st a = .bits .i64 x) (hb : evalOperand st b = .bits .i64 y) :
    stepInstrBy rc st (.add d .none .i64 a b) = .inr (bindReg st d (.bits .i64 (x + y))) := by
  simp [stepInstrBy, ha, hb, binResult, flagsOverflow] <;> rfl

theorem step_sub (ha : evalOperand st a = .bits .i64 x) (hb : evalOperand st b = .bits .i64 y) :
    stepInstrBy rc st (.sub d .none .i64 a b) = .inr (bindReg st d (.bits .i64 (x - y))) := by
  simp [stepInstrBy, ha, hb, binResult, flagsOverflow] <;> rfl

theorem step_mul (ha : evalOperand st a = .bits .i64 x) (hb : evalOperand st b = .bits .i64 y) :
    stepInstrBy rc st (.mul d .none .i64 a b) = .inr (bindReg st d (.bits .i64 (x * y))) := by
  simp [stepInstrBy, ha, hb, binResult, flagsOverflow] <;> rfl

theorem step_xor (ha : evalOperand st a = .bits .i64 x) (hb : evalOperand st b = .bits .i64 y) :
    stepInstrBy rc st (.xor d .i64 a b) = .inr (bindReg st d (.bits .i64 (x ^^^ y))) := by
  simp [stepInstrBy, ha, hb, binResult, flagsOverflow] <;> rfl

theorem step_and (ha : evalOperand st a = .bits .i64 x) (hb : evalOperand st b = .bits .i64 y) :
    stepInstrBy rc st (.and_ d .i64 a b) = .inr (bindReg st d (.bits .i64 (x &&& y))) := by
  simp [stepInstrBy, ha, hb, binResult, flagsOverflow] <;> rfl

/-- `shl` without flags on an in-range amount yields the shifted word (no poison). -/
theorem step_shl (ha : evalOperand st a = .bits .i64 x) (hb : evalOperand st b = .bits .i64 y)
    (hy : y.toNat < 64) :
    stepInstrBy rc st (.shl d .none .i64 a b) = .inr (bindReg st d (.bits .i64 (x <<< y))) := by
  have hy' : ¬ (IntWidth.i64.bits ≤ y.toNat) := by
    show ¬ (64 ≤ y.toNat); omega
  simp [stepInstrBy, ha, hb, shiftResult, flagsOverflow]
  split
  · next h => exact absurd h hy'
  · rfl

theorem mask63_lt (y : BitVec 64) : (y &&& 63#64).toNat < 64 := by
  rw [BitVec.toNat_and]
  have : (63#64).toNat = 63 := rfl
  rw [this]
  have := Nat.and_le_right (n := y.toNat) (m := 63)
  omega

theorem evalOperand_c64 (n : UInt64) : evalOperand st (c64 n) = .bits .i64 n.toBitVec := rfl

end Base

/-! ## Emission invariant -/

/-- Operands an emitter may return after the code array reached size `n`. -/
def OpOk (n : Nat) : Operand → Prop
  | .reg r => r = "cd.acc" ∨ r = "cd.n1" ∨ ∃ k, k < n ∧ r = tmp k
  | .constInt _ _ => True
  | _ => False

theorem OpOk.mono {n m : Nat} (h : n ≤ m) : ∀ {op : Operand}, OpOk n op → OpOk m op
  | .reg _, hop => by
    rcases hop with h1 | h1 | ⟨k, hk, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨k, by omega, h1⟩)
  | .constInt _ _, _ => trivial

/-- Bindings that are all fresh temporaries with index at least `n`. -/
def FreshFrom (n : Nat) (extra : List (RegName × LLVMVal)) : Prop :=
  ∀ p ∈ extra, ∃ k, n ≤ k ∧ p.1 = tmp k

theorem FreshFrom.mono {n m : Nat} (h : n ≤ m) {extra : List (RegName × LLVMVal)} :
    FreshFrom m extra → FreshFrom n extra := fun hf p hp =>
  let ⟨k, hk, he⟩ := hf p hp; ⟨k, by omega, he⟩

/-- Extending the register file with fresh temporaries does not change an older operand. -/
theorem evalOperand_extend (st : ExecState) {n : Nat} {extra : List (RegName × LLVMVal)}
    (hf : FreshFrom n extra) : ∀ {op : Operand}, OpOk n op →
      evalOperand { st with regs := extra ++ st.regs } op = evalOperand st op
  | .reg r, hop => by
    have hne : ∀ p ∈ extra, p.1 ≠ r := by
      intro p hp heq
      obtain ⟨k, hk, hpk⟩ := hf p hp
      rw [hpk] at heq
      rcases hop with h1 | h1 | ⟨j, hj, h1⟩
      · exact tmp_ne_acc k (heq.trans h1)
      · exact tmp_ne_n1 k (heq.trans h1)
      · have := tmp_inj (heq.trans h1); omega
    simp only [evalOperand, lookupReg]
    rw [lookup_append_of_ne extra st.regs hne]
  | .constInt _ _, _ => rfl

/-- The environment the countdown body provides to the step expression. -/
def Env (acc pred : BitVec 64) (st : ExecState) : Prop :=
  lookupReg st "cd.acc" = some (.bits .i64 acc) ∧ lookupReg st "cd.n1" = some (.bits .i64 pred)

theorem Env.extend {acc pred : BitVec 64} {st : ExecState} {n : Nat}
    {extra : List (RegName × LLVMVal)} (h : Env acc pred st) (hf : FreshFrom n extra) :
    Env acc pred { st with regs := extra ++ st.regs } := by
  constructor
  · have := evalOperand_extend st hf (op := .reg "cd.acc") (Or.inl rfl)
    simp only [evalOperand, lookupReg] at this
    simp only [lookupReg] at h ⊢
    rw [lookup_append_of_ne]; exact h.1
    intro p hp heq; obtain ⟨k, _, hk⟩ := hf p hp; exact tmp_ne_acc k (hk ▸ heq)
  · simp only [lookupReg] at h ⊢
    rw [lookup_append_of_ne]; exact h.2
    intro p hp heq; obtain ⟨k, _, hk⟩ := hf p hp; exact tmp_ne_n1 k (hk ▸ heq)

/-- Correctness of one emitter run from code array `code` and machine state `st`. -/
def Correct (rc : RunCall) (m : Emit Operand) (v : BitVec 64) (code : Array LLVMInstr)
    (st : ExecState) : Prop :=
  code.size ≤ (m.run code).2.size ∧
  ∃ (new : List LLVMInstr) (extra : List (RegName × LLVMVal)),
    (m.run code).2.toList = code.toList ++ new ∧
    FreshFrom code.size extra ∧
    execInstrsBy rc st new = .inr { st with regs := extra ++ st.regs } ∧
    OpOk (m.run code).2.size (m.run code).1 ∧
    evalOperand { st with regs := extra ++ st.regs } (m.run code).1 = .bits .i64 v

/-- An emitter is good for value `v` if it is correct from every code array and every state
providing the accumulator/predecessor environment. -/
def Good (rc : RunCall) (acc pred : BitVec 64) (m : Emit Operand) (v : BitVec 64) : Prop :=
  ∀ code st, Env acc pred st → Correct rc m v code st

theorem good_pure (rc : RunCall) {acc pred v : BitVec 64} (op : Operand) (hok : OpOk 0 op)
    (hv : ∀ st, Env acc pred st → evalOperand st op = .bits .i64 v) :
    Good rc acc pred (pure op) v := by
  intro code st henv
  refine ⟨Nat.le_refl _, [], [], by simp [StateT.run, pure, StateT.pure], ?_, ?_, ?_, ?_⟩
  · intro p hp; simp at hp
  · simp [execInstrsBy]
  · exact OpOk.mono (Nat.zero_le _) hok
  · show evalOperand { st with regs := [] ++ st.regs } op = _
    simpa using hv st henv

theorem lookup_head (st : ExecState) (d : RegName) (val : LLVMVal) (rest : List (RegName × LLVMVal)) :
    evalOperand { st with regs := (d, val) :: rest } (.reg d) = val := by
  simp [evalOperand, lookupReg, List.lookup]

/-- One emitted instruction combining the results of two sub-emitters. -/
theorem good_binary (rc : RunCall) {acc pred v₁ v₂ v : BitVec 64}
    (mk : RegName → Operand → Operand → LLVMInstr) (l r : Emit Operand)
    (hstep : ∀ st d a b, evalOperand st a = .bits .i64 v₁ → evalOperand st b = .bits .i64 v₂ →
      stepInstrBy rc st (mk d a b) = .inr (bindReg st d (.bits .i64 v)))
    (hl : Good rc acc pred l v₁) (hr : Good rc acc pred r v₂) :
    Good rc acc pred (binary mk l r) v := by
  intro code st henv
  obtain ⟨hs1, new1, ex1, hc1, hf1, hx1, hok1, hv1⟩ := hl code st henv
  have henv1 := henv.extend hf1
  obtain ⟨hs2, new2, ex2, hc2, hf2, hx2, hok2, hv2⟩ := hr (l.run code).2 _ henv1
  have hrun : (binary mk l r).run code =
      (.reg (tmp (r.run (l.run code).2).2.size),
        (r.run (l.run code).2).2.push
          (mk (tmp (r.run (l.run code).2).2.size) (l.run code).1 (r.run (l.run code).2).1)) := rfl
  rw [Correct, hrun]
  have hva : evalOperand { st with regs := ex2 ++ (ex1 ++ st.regs) } (l.run code).1 =
      .bits .i64 v₁ := by
    have := evalOperand_extend { st with regs := ex1 ++ st.regs } hf2 hok1
    simpa [hv1] using this
  refine ⟨by simp; omega, new1 ++ new2 ++
      [mk (tmp (r.run (l.run code).2).2.size) (l.run code).1 (r.run (l.run code).2).1],
    (tmp (r.run (l.run code).2).2.size, .bits .i64 v) :: (ex2 ++ ex1), ?_, ?_, ?_, ?_, ?_⟩
  · simp [Array.toList_push, hc2, hc1]
  · intro p hp
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with hp | hp | hp
    · exact ⟨(r.run (l.run code).2).2.size, by omega, by rw [hp]⟩
    · obtain ⟨k, hk, he⟩ := hf2 p hp; exact ⟨k, by omega, he⟩
    · exact hf1 p hp
  · rw [execInstrsBy_append, execInstrsBy_append, hx1]
    simp only
    rw [hx2]
    simp only [execInstrsBy]
    rw [hstep _ _ _ _ hva (by simpa using hv2)]
    simp [bindReg, List.append_assoc]
  · exact Or.inr (Or.inr ⟨_, by simp, rfl⟩)
  · exact lookup_head _ _ _ _

/-- One emitted instruction applied to the result of a single sub-emitter. -/
theorem good_unary (rc : RunCall) {acc pred v₁ v : BitVec 64}
    (mk : RegName → Operand → LLVMInstr) (m : Emit Operand)
    (hstep : ∀ st d a, evalOperand st a = .bits .i64 v₁ →
      stepInstrBy rc st (mk d a) = .inr (bindReg st d (.bits .i64 v)))
    (hm : Good rc acc pred m v₁) :
    Good rc acc pred (do let y ← m; emit fun d => mk d y) v := by
  intro code st henv
  obtain ⟨hs1, new1, ex1, hc1, hf1, hx1, hok1, hv1⟩ := hm code st henv
  have hrun : (do let y ← m; emit fun d => mk d y : Emit Operand).run code =
      (.reg (tmp (m.run code).2.size),
        (m.run code).2.push (mk (tmp (m.run code).2.size) (m.run code).1)) := rfl
  rw [Correct, hrun]
  refine ⟨by simp; omega, new1 ++ [mk (tmp (m.run code).2.size) (m.run code).1],
    (tmp (m.run code).2.size, .bits .i64 v) :: ex1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Array.toList_push, hc1]
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with hp | hp
    · exact ⟨(m.run code).2.size, by omega, by rw [hp]⟩
    · exact hf1 p hp
  · rw [execInstrsBy_append, hx1]
    simp only [execInstrsBy]
    rw [hstep _ _ _ hv1]
    simp [bindReg]
  · exact Or.inr (Or.inr ⟨_, by simp, rfl⟩)
  · exact lookup_head _ _ _ _

/-- The `shl` arm of `emitWord`, factored as mask-then-shift. -/
theorem emitWord_shl_eq (a b : WordExpr) :
    emitWord (.shl a b) =
      binary (fun d x amt => .shl d .none .i64 x amt) (emitWord a)
        (do let y ← emitWord b; emit fun d => .and_ d .i64 y (c64 63)) := rfl

/-! ## Compiler induction -/

theorem emitWord_good (rc : RunCall) (acc pred : BitVec 64) :
    ∀ e : WordExpr, Good rc acc pred (emitWord e) (e.denote acc pred)
  | .acc => good_pure rc _ (Or.inl rfl) fun _ h => by simp [evalOperand, h.1, WordExpr.denote]
  | .pred => good_pure rc _ (Or.inr (Or.inl rfl)) fun _ h => by simp [evalOperand, h.2, WordExpr.denote]
  | .lit n => good_pure rc _ trivial fun st _ => evalOperand_c64 st n
  | .add a b => good_binary rc _ _ _
      (fun st d x y hx hy => step_add rc st d x y _ _ hx hy)
      (emitWord_good rc acc pred a) (emitWord_good rc acc pred b)
  | .sub a b => good_binary rc _ _ _
      (fun st d x y hx hy => step_sub rc st d x y _ _ hx hy)
      (emitWord_good rc acc pred a) (emitWord_good rc acc pred b)
  | .mul a b => good_binary rc _ _ _
      (fun st d x y hx hy => step_mul rc st d x y _ _ hx hy)
      (emitWord_good rc acc pred a) (emitWord_good rc acc pred b)
  | .xor a b => good_binary rc _ _ _
      (fun st d x y hx hy => step_xor rc st d x y _ _ hx hy)
      (emitWord_good rc acc pred a) (emitWord_good rc acc pred b)
  | .shl a b => by
    rw [emitWord_shl_eq]
    refine good_binary rc _ _ _
      (fun st d x y hx hy => step_shl rc st d x y _ _ hx hy (mask63_lt _))
      (emitWord_good rc acc pred a) ?_
    exact good_unary rc _ _
      (fun st d y hy => step_and rc st d y (c64 63) _ _ hy (evalOperand_c64 st 63))
      (emitWord_good rc acc pred b)

/-! ## Headline statements -/

/-- The code emitted for the countdown step from an empty array (exactly as `template` does)
runs without fault under any call handler, its result operand evaluates to the denotation, and
only fresh `cd.t{k}` registers are added: memory, globals, `prevBlock` and every other register
binding are unchanged. -/
theorem emitWord_correct (rc : RunCall) (acc pred : BitVec 64) (e : WordExpr) (st : ExecState)
    (hacc : lookupReg st "cd.acc" = some (.bits .i64 acc))
    (hpred : lookupReg st "cd.n1" = some (.bits .i64 pred)) :
    ∃ st', execInstrsBy rc st ((emitWord e).run #[]).2.toList = .inr st' ∧
      evalOperand st' ((emitWord e).run #[]).1 = .bits .i64 (e.denote acc pred) ∧
      st'.mem = st.mem ∧ st'.globals = st.globals ∧ st'.prevBlock = st.prevBlock ∧
      (∀ r, (∀ k, r ≠ tmp k) → lookupReg st' r = lookupReg st r) := by
  obtain ⟨_, new, extra, hc, hf, hx, _, hv⟩ := emitWord_good rc acc pred e #[] st ⟨hacc, hpred⟩
  have hnew : ((emitWord e).run #[]).2.toList = new := by simpa using hc
  refine ⟨_, hnew ▸ hx, hv, rfl, rfl, rfl, ?_⟩
  intro r hr
  simp only [lookupReg]
  apply lookup_append_of_ne
  intro p hp heq
  obtain ⟨k, _, hk⟩ := hf p hp
  exact hr k (heq ▸ hk)

/-- The `cd.body` block body of the template (`cd.n1 := cd.n - 1` followed by the emitted
step code) computes `step(acc, n - 1)` without touching memory. -/
theorem countdown_body_correct (rc : RunCall) (acc n : BitVec 64) (e : WordExpr)
    (st : ExecState)
    (hacc : lookupReg st "cd.acc" = some (.bits .i64 acc))
    (hn : lookupReg st "cd.n" = some (.bits .i64 n)) :
    ∃ st', execInstrsBy rc st
        (.sub "cd.n1" .none .i64 (.reg "cd.n") (c64 1) :: ((emitWord e).run #[]).2.toList) =
          .inr st' ∧
      evalOperand st' ((emitWord e).run #[]).1 = .bits .i64 (e.denote acc (n - 1)) ∧
      lookupReg st' "cd.n1" = some (.bits .i64 (n - 1 : BitVec 64)) ∧
      st'.mem = st.mem ∧ st'.globals = st.globals ∧ st'.prevBlock = st.prevBlock := by
  have hstep := step_sub rc st "cd.n1" (.reg "cd.n") (c64 1) n 1
    (by simp [evalOperand, hn]) (evalOperand_c64 st 1)
  let st1 := bindReg st "cd.n1" (.bits .i64 (n - 1 : BitVec 64))
  have hacc1 : lookupReg st1 "cd.acc" = some (.bits .i64 acc) := by
    simpa [st1, bindReg, lookupReg, List.lookup] using hacc
  have hpred1 : lookupReg st1 "cd.n1" = some (.bits .i64 (n - 1 : BitVec 64)) := by
    simp [st1, bindReg, lookupReg]
  obtain ⟨st', hx, hv, hm, hg, hp, hr⟩ := emitWord_correct rc acc (n - 1) e st1 hacc1 hpred1
  refine ⟨st', ?_, hv, ?_, hm, hg, hp⟩
  · simp only [execInstrsBy]; rw [hstep]; exact hx
  · rw [hr _ (fun k h => tmp_ne_n1 k h.symm)]; exact hpred1

#print axioms step_add
#print axioms step_sub
#print axioms step_mul
#print axioms step_xor
#print axioms step_and
#print axioms step_shl
#print axioms mask63_lt
#print axioms tmp_inj
#print axioms good_binary
#print axioms good_unary
#print axioms emitWord_good
#print axioms emitWord_correct
#print axioms countdown_body_correct

end LeanNative.Countdown
