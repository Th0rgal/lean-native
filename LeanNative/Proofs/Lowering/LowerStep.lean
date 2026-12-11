import LeanNative.Proofs.Lowering.LowerValue
import LeanNative.Proofs.Lowering.LowerFuel

/-!
# Track B: instruction-level simulation for straight-line scalar code

This file gives one lemma per instruction that `lowerPrimOp` emits for the ring, bitwise and
unsigned-compare `PrimOp`s. When the operands evaluate to the truncations of the `LNIR0`
arguments (`ValLL`), two things hold. `evalPrimOp` succeeds on the `LNIR0` side, and the
emitted instruction binds its destination register to an `LLVMAst` value that is `ValLL`-related
to that result. Every lemma holds for every scalar width.

The straight-line simulation chains these lemmas through `execInstrsBy`.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

/-- The `res` table of `binResult`. -/
def binRes (kind : String) {w : Nat} (a b : BitVec w) : BitVec w :=
  match kind with
  | "add" => a + b
  | "sub" => a - b
  | "mul" => a * b
  | "and" => a &&& b
  | "or" => a ||| b
  | "xor" => a ^^^ b
  | _ => a

theorem binResult_bits (dst : RegName) (st : ExecState) (w : IntWidth) (a b : BitVec w.bits) (kind : String) :
    binResult dst st w .none (.bits w a) (.bits w b) kind = .inr (bindReg st dst (.bits w (binRes kind a b))) := by
  simp only [binResult, flagsOverflow, dite_true]
  rfl

@[simp] theorem scalarTy_beq_self (s : ScalarTy) : (s == s) = true := by cases s <;> rfl

/-- Operand `op` holds the truncation of the word payload `a`. -/
def OpWord (σ : ExecState) (s : ScalarTy) (op : Operand) (a : BitVec 64) : Prop :=
  evalOperand σ op = .bits (intWidthOfScalar s) (tr s a)

/-- Shape of a binary-op simulation fact. -/
def BinSim (op : PrimOp) (ins : LLVMInstr) (σ : ExecState) (dst : RegName) (s : ScalarTy) (a b : BitVec 64) (R : RunCall) (h : Heap) : Prop :=
  ∃ c lv, evalPrimOp op [.word s a, .word s b] h = some (.word s c) ∧
    stepInstrBy R σ ins = .inr (bindReg σ dst lv) ∧ ValLL (.scalar s) (.word s c) lv

theorem add_sim {R σ dst s oa ob a b} (h : Heap) (ha : OpWord σ s oa a) (hb : OpWord σ s ob b) :
    BinSim (.add s) (.add dst .none (intWidthOfScalar s) oa ob) σ dst s a b R h := by
  refine ⟨s.clamp (a + b), _, by simp [evalPrimOp], ?_, valLL_word.2 rfl⟩
  simp only [OpWord] at ha hb
  simp only [stepInstrBy, ha, hb, binResult_bits]; simp [binRes, tr_add]

theorem sub_sim {R σ dst s oa ob a b} (h : Heap) (ha : OpWord σ s oa a) (hb : OpWord σ s ob b) :
    BinSim (.sub s) (.sub dst .none (intWidthOfScalar s) oa ob) σ dst s a b R h := by
  refine ⟨s.clamp (a - b), _, by simp [evalPrimOp], ?_, valLL_word.2 rfl⟩
  simp only [OpWord] at ha hb
  simp only [stepInstrBy, ha, hb, binResult_bits]; simp [binRes, tr_sub]

theorem mul_sim {R σ dst s oa ob a b} (h : Heap) (ha : OpWord σ s oa a) (hb : OpWord σ s ob b) :
    BinSim (.mul s) (.mul dst .none (intWidthOfScalar s) oa ob) σ dst s a b R h := by
  refine ⟨s.clamp (a * b), _, by simp [evalPrimOp], ?_, valLL_word.2 rfl⟩
  simp only [OpWord] at ha hb
  simp only [stepInstrBy, ha, hb, binResult_bits]; simp [binRes, tr_mul]

theorem and_sim {R σ dst s oa ob a b} (h : Heap) (ha : OpWord σ s oa a) (hb : OpWord σ s ob b) :
    BinSim (.band s) (.and_ dst (intWidthOfScalar s) oa ob) σ dst s a b R h := by
  refine ⟨s.clamp (a &&& b), _, by simp [evalPrimOp], ?_, valLL_word.2 rfl⟩
  simp only [OpWord] at ha hb
  simp only [stepInstrBy, ha, hb, binResult_bits]; simp [binRes, tr_and]

theorem or_sim {R σ dst s oa ob a b} (h : Heap) (ha : OpWord σ s oa a) (hb : OpWord σ s ob b) :
    BinSim (.bor s) (.or_ dst (intWidthOfScalar s) oa ob) σ dst s a b R h := by
  refine ⟨s.clamp (a ||| b), _, by simp [evalPrimOp], ?_, valLL_word.2 rfl⟩
  simp only [OpWord] at ha hb
  simp only [stepInstrBy, ha, hb, binResult_bits]; simp [binRes, tr_or]

theorem xor_sim {R σ dst s oa ob a b} (h : Heap) (ha : OpWord σ s oa a) (hb : OpWord σ s ob b) :
    BinSim (.bxor s) (.xor dst (intWidthOfScalar s) oa ob) σ dst s a b R h := by
  refine ⟨s.clamp (a ^^^ b), _, by simp [evalPrimOp], ?_, valLL_word.2 rfl⟩
  simp only [OpWord] at ha hb
  simp only [stepInstrBy, ha, hb, binResult_bits]; simp [binRes, tr_xor]

/-- `icmp` on two width-`w` integers. -/
theorem icmp_bits (R : RunCall) (σ : ExecState) (dst : RegName) (p : ICmpPred) (w : IntWidth) (oa ob : Operand)
    (a b : BitVec w.bits) (ha : evalOperand σ oa = .bits w a) (hb : evalOperand σ ob = .bits w b) :
    stepInstrBy R σ (.icmp dst p (.int w) oa ob) =
      .inr (bindReg σ dst (.bits .i1 (if icmpEval p w a b then 1#1 else 0#1))) := by
  show (match evalOperand σ oa, evalOperand σ ob with
    | .poison, _ => _ | _, .poison => _ | .bits wa va, .bits wb vb => _ | _, _ => _) = _
  rw [ha, hb]; simp only [dite_true]
  cases icmpEval p w a b <;> rfl

theorem valLL_bool (c : Bool) :
    ValLL (.scalar .i1) (.word .i1 (if c then 1#64 else 0#64)) (.bits .i1 (if c then 1#1 else 0#1)) := by
  cases c <;> exact ⟨rfl, rfl⟩

/-- Unsigned comparisons and equality: `eq`, `ne`, `ult`, `ule` lower to one `icmp` to `i1`. -/
theorem cmp_sim {R σ dst s oa ob a b} (h : Heap) (ha : OpWord σ s oa a) (hb : OpWord σ s ob b)
    (op : PrimOp) (p : ICmpPred)
    (hop : (op = .eq s ∧ p = .eq) ∨ (op = .ne s ∧ p = .ne) ∨ (op = .ult s ∧ p = .ult) ∨ (op = .ule s ∧ p = .ule)) :
    ∃ c : Bool, evalPrimOp op [.word s a, .word s b] h = some (.word .i1 (if c then 1#64 else 0#64)) ∧
      stepInstrBy R σ (.icmp dst p (.int (intWidthOfScalar s)) oa ob) =
        .inr (bindReg σ dst (.bits .i1 (if c then 1#1 else 0#1))) := by
  simp only [OpWord] at ha hb
  rw [icmp_bits R σ dst p _ oa ob _ _ ha hb]
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨tr s a == tr s b, ?_, rfl⟩
    simp only [evalPrimOp, scalarTy_beq_self, Bool.and_self, ite_true, clamp_beq]
  · refine ⟨tr s a != tr s b, ?_, rfl⟩
    simp only [evalPrimOp, scalarTy_beq_self, Bool.and_self, ite_true, bne, clamp_beq]
  · refine ⟨(tr s a).ult (tr s b), ?_, rfl⟩
    simp only [evalPrimOp, scalarTy_beq_self, Bool.and_self, ite_true, clamp_ult]
  · refine ⟨(tr s a).ule (tr s b), ?_, rfl⟩
    simp only [evalPrimOp, scalarTy_beq_self, Bool.and_self, ite_true, clamp_ule]

end LeanNative.Proofs.Lowering.LowerSim
