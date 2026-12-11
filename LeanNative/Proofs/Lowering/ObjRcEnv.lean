import LeanNative.Proofs.Lowering.ObjLetOp
import LeanNative.Proofs.Lowering.ObjRcDec

/-!
# Track B (object lowering 17/n): `rcDec` against `HeapMemS` and `EnvLLO`

`rcDecS_instrs_sim` is the `HeapMemS` version of `rcDec_instrs_sim`: `n` copies of
`call void @lean_native_rt_dec(ptr x)` under an oracle with `ShimOwn` and `ShimMono` implement
`decSteps v n`. They keep `HeapMemS φ` (with the same `φ`) and the `dec` side conditions, and leave
registers and globals unchanged.

`rcDec_env_step` is the code-level step for `rcDec src (n+1)` on an object variable. It takes the
source's single `heapRcDec h v (n+1)` (equal to `decSteps` under `KeysNodup`) and the lowering's
`emitRtCall`, and re-establishes `EnvLLO φ` over the new memory.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi LeanNative.Proofs.Lowering.RcSplit LeanNative.Proofs.Passes.HeapRename

/-- **`rcDec` keeps `HeapMemS`.** -/
theorem rcDecS_instrs_sim {oracle : Oracle} (hS : ShimOwn oracle) (hMo : ShimMono oracle) (mod_ : LLVMModule)
    (k : Nat) (hnf : mod_.fns.find? (fun f => f.name == "lean_native_rt_dec") = none) (op : Operand)
    (cc : CallingConv) (φ : AddrMap) (v : Val) (lv : LLVMVal) (hv : ValRel φ v lv) :
    ∀ n h st h', HeapMemS φ h st.mem → RcBound h → KeysNodup h → h.cells.length ≤ decFuel →
      (∀ s : ExecState, s.regs = st.regs → s.globals = st.globals → evalTypedOperand s (.ptr 0) op = lv) →
      decSteps v n h = some h' →
      ∃ st', execInstrsBy (RC oracle mod_ k) st (List.replicate n (decCall op cc)) = .inr st' ∧
        HeapMemS φ h' st'.mem ∧ RcBound h' ∧ KeysNodup h' ∧ h'.cells.length ≤ decFuel ∧
        st'.regs = st.regs ∧ st'.globals = st.globals := by
  have hvb : ValBits φ v (valWord φ v) := by
    obtain ⟨p, hp, -⟩ := hv; exact (valBits_eq hp).2
  intro n
  induction n with
  | zero =>
    intro h st h' H hb hk hlen _ hs
    simp only [decSteps, Option.some.injEq] at hs; subst hs
    exact ⟨st, rfl, H, hb, hk, hlen, rfl, rfl⟩
  | succ n ih =>
    intro h st h' H hb hk hlen hev hs
    simp only [decSteps] at hs
    cases hd : heapRcDec h v 1 with
    | none => simp [hd] at hs
    | some h1 =>
      simp only [hd, Option.bind_some] at hs
      obtain ⟨σ1, horc, H1⟩ := heapMemS_dec hS hMo H hb hlen hv hd
      obtain ⟨-, -, -, hb1, -⟩ := (memDec_sim φ h.cells.length decFuel hlen).1 h st.mem v h1 H.1 hb hvb hd
      obtain ⟨hk1, hlen1⟩ := (heapRcDec_length_le decFuel _).1 h v 1 h1 hd ⟨hk, hlen⟩
      have hev0 := hev st rfl rfl
      obtain ⟨st', hx, H', hb', hk', hlen', hr, hg⟩ := ih h1 { st with mem := σ1 } h' H1 hb1 hk1 hlen1
        (fun s hr hg => hev s hr hg) hs
      refine ⟨st', ?_, H', hb', hk', hlen', hr, hg⟩
      rw [List.replicate_succ, execInstrsBy]
      have hstep : stepInstrBy (RC oracle mod_ k) st (decCall op cc) = .inr { st with mem := σ1 } := by
        simp only [stepInstrBy, List.map, hev0]
        simp [runCallWith, intrinsicResult, hnf, horc]
      rw [hstep]
      exact hx

theorem evalOperand_regs {n : Nat} {op : Operand} {σ σ' : ExecState} (hr : σ'.regs = σ.regs) (h : OpOld n op) :
    evalOperand σ' op = evalOperand σ op := by
  rcases h with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩
  · simp [evalOperand, lookupReg, hr]
  · rfl

/-- `EnvLLO` only reads registers. -/
theorem EnvLLO.regs {φ st env σ σ'} (hE : EnvLLO φ st env σ) (hr : σ'.regs = σ.regs) : EnvLLO φ st env σ' := by
  intro x ty op h
  obtain ⟨v, h1, h2, h4⟩ := hE x ty op h
  exact ⟨v, h1, by rw [evalOperand_regs hr h4]; exact h2, h4⟩

theorem emitRtCall_dec {st : LowerState} {op : Operand} {i : LLVMInstr} {st1 : LowerState}
    (h : emitRtCall st none .void "lean_native_rt_dec" [(.ptr 0, op)] = some (i, st1)) :
    i = decCall op .ccc ∧ st1 = st.needExtern "lean_native_rt_dec" := by
  have hv : validateRuntimeShimCall "lean_native_rt_dec" [.ptr 0] .void = true := by decide
  simp [emitRtCall, hv] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem needExtern_vars (st : LowerState) (s : String) :
    (st.needExtern s).varTys = st.varTys ∧ (st.needExtern s).varOps = st.varOps ∧
    (st.needExtern s).nextTmp = st.nextTmp := by
  unfold LowerState.needExtern
  split <;> simp

/-- **`rcDec src (n+1)` on an object variable, at the code level.** -/
theorem rcDec_env_step {oracle : Oracle} (hS : ShimOwn oracle) (hMo : ShimMono oracle) {mod_ : LLVMModule}
    (hM : NoShimFns mod_) (k : Nat) {φ : AddrMap} {st st1 : LowerState} {env : VarEnv} {σ : ExecState}
    {src : VarId} {op : Operand} {i : LLVMInstr} {n : Nat} {h h' : Heap} {v : Val}
    (hE : EnvLLO φ st env σ) (hl : st.lookupVar? src = some (.obj, op))
    (he : emitRtCall st none .void "lean_native_rt_dec" [(.ptr 0, op)] = some (i, st1))
    (H : HeapMemS φ h σ.mem) (hb : RcBound h) (hk : KeysNodup h) (hlen : h.cells.length ≤ decFuel)
    (hsv : env.lookup? src = some v) (hd : heapRcDec h v (n + 1) = some h') :
    ∃ σ', execInstrsBy (RC oracle mod_ k) σ (List.replicate (n + 1) i) = .inr σ' ∧
      HeapMemS φ h' σ'.mem ∧ RcBound h' ∧ KeysNodup h' ∧ h'.cells.length ≤ decFuel ∧
      EnvLLO φ st1 env σ' ∧ σ'.regs = σ.regs ∧ σ'.globals = σ.globals := by
  obtain ⟨rfl, rfl⟩ := emitRtCall_dec he
  obtain ⟨v', hv', hrel, hold⟩ := hE.obj hl
  rw [hsv] at hv'
  cases hv'
  rw [heapRcDec_eq_decSteps v n h hk] at hd
  obtain ⟨σ', hx, H', hb', hk', hlen', hr, hg⟩ :=
    rcDecS_instrs_sim hS hMo mod_ k (hM _ (by simp)) op .ccc φ v _ hrel (n + 1) h σ h' H hb hk hlen
      (fun s hr _ => by rw [evalTyped_old s _ hold, evalOperand_regs hr hold]) hd
  obtain ⟨h1, h2, h3⟩ := needExtern_vars st "lean_native_rt_dec"
  exact ⟨σ', hx, H', hb', hk', hlen', (hE.regs hr).congr h1 h2 (Nat.le_of_eq h3.symm), hr, hg⟩

end LeanNative.Proofs.Lowering.ObjRel
