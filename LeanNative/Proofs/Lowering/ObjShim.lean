import LeanNative.Proofs.Lowering.ObjDec

/-!
# Track B (object lowering 5/n): the `ctor_get` clause (`projObj`) and the first `*_sim` lemma (`rcInc`)

`LLVMLower` lowers `projObj idx` to `lean_native_rt_ctor_get(x, idx)` when `idx < 2^31`. The heap step is
`(h.lookup? a).bind (·.objs[idx]?)`: it reads the field and changes neither rc nor memory. `ShimProj`
states this up to `HeapMem` / `ValRel`. `rtOracle` reads the word at `φ a + 16 + 8·idx` and satisfies it
(`rtOracle_shimProj`).

`ShimProj` is kept separate from `ShimOwn`, so every existing `ShimOwn` statement is unchanged.

`rcInc_instrs_sim` is the first LLVM-level simulation lemma under `ShimOwn oracle`. `rcInc x n` on an
obj variable lowers to `n` copies of `call void @lean_native_rt_inc(ptr x)`. Executed with any oracle
satisfying `ShimOwn`, the copies match the heap's `n` unit increments (`incSteps`, which equals
`heapRcInc h v n` for `n ≥ 1` by `heapRcInc_eq_incSteps`). `HeapMem` is preserved, and only memory changes.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Proofs.Lowering.RcSplit

/-- **`ShimProj oracle`**: `lean_native_rt_ctor_get x i` returns field `i` of the cell `x` points to,
related by `ValRel`, and leaves memory unchanged. -/
def ShimProj (oracle : Oracle) : Prop :=
  ∀ φ h σ a o lv i v, HeapMem φ h σ → ValRel φ (.ptr a) lv → h.lookup? a = some o → o.objs[i]? = some v →
    i < 2 ^ 31 →
    ∃ lv', oracle "lean_native_rt_ctor_get" [lv, .bits .i32 (BitVec.ofNat 32 i)] σ =
        some { dst := some lv', mem := σ } ∧ ValRel φ v lv'

theorem rtOracle_ctor_get_eq (σ : ByteMem) (p : BitVec 64) (i : BitVec 32) :
    rtOracle "lean_native_rt_ctor_get" [.ptr p, .bits .i32 i] σ =
      (decode8 (σ.readBytesAt (p.toNat + 16 + 8 * i.toNat) 8)).map
        fun w => { dst := some (.ptr w), mem := σ } := by
  simp [rtOracle]; rfl

/-- **`rtOracle` satisfies `ShimProj`.** -/
theorem rtOracle_shimProj : ShimProj rtOracle := by
  intro φ h σ a o lv i v H hv hl hi hi31
  obtain ⟨p, rfl, rfl⟩ := hv
  obtain ⟨ht, -⟩ := toNat_ptr H hl
  have hit : (BitVec.ofNat 32 i).toNat = i := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  obtain ⟨q, hq, hr⟩ := (H.2.2.1 a o hl).2.2 i v hi
  refine ⟨.ptr q, ?_, q, hq, rfl⟩
  rw [rtOracle_ctor_get_eq, ht, hit, hr, decode8_bytes8]
  rfl

/-- One `call void @lean_native_rt_inc(ptr x)`, where `x` names no function in the module. -/
abbrev incCall (op : Operand) (cc : CallingConv) : LLVMInstr :=
  .call none .void "lean_native_rt_inc" [(.ptr 0, op)] cc

/-- **`rcInc` simulation.** `n` inc calls under a `ShimOwn` oracle implement `incSteps v n`, preserving
`HeapMem` and leaving registers and globals unchanged. -/
theorem rcInc_instrs_sim {oracle : Oracle} (hS : ShimOwn oracle) (mod_ : LLVMModule) (k : Nat)
    (hnf : mod_.fns.find? (fun f => f.name == "lean_native_rt_inc") = none) (op : Operand) (cc : CallingConv)
    (φ : AddrMap) (v : Val) (lv : LLVMVal) (hv : ValRel φ v lv) :
    ∀ n h st h', HeapMem φ h st.mem →
      (∀ s : ExecState, s.regs = st.regs → s.globals = st.globals → evalTypedOperand s (.ptr 0) op = lv) →
      incSteps v n h = some h' →
      ∃ st', execInstrsBy (fun s d c r g a => runCallWith mod_ (k + 1) s d c r g a oracle) st
          (List.replicate n (incCall op cc)) = .inr st' ∧
        HeapMem φ h' st'.mem ∧ st'.regs = st.regs ∧ st'.globals = st.globals := by
  intro n
  induction n with
  | zero =>
    intro h st h' H _ hs
    simp only [incSteps, Option.some.injEq] at hs; subst hs
    exact ⟨st, rfl, H, rfl, rfl⟩
  | succ n ih =>
    intro h st h' H hev hs
    simp only [incSteps] at hs
    cases hi : heapRcInc h v 1 with
    | none => simp [hi] at hs
    | some h1 =>
      simp only [hi, Option.bind_some] at hs
      obtain ⟨σ1, horc, H1⟩ := hS.1 φ h st.mem v lv h1 H hv hi
      have hev0 := hev st rfl rfl
      obtain ⟨st', hx, H', hr, hg⟩ := ih h1 { st with mem := σ1 } h' H1
        (fun s hr hg => hev s hr hg) hs
      refine ⟨st', ?_, H', hr, hg⟩
      rw [List.replicate_succ, execInstrsBy]
      have hstep : stepInstrBy (fun s d c r g a => runCallWith mod_ (k + 1) s d c r g a oracle) st (incCall op cc) =
          .inr { st with mem := σ1 } := by
        simp only [incCall, stepInstrBy, List.map, hev0]
        simp [runCallWith, intrinsicResult, hnf, horc]
      rw [hstep]
      exact hx

end LeanNative.Proofs.Lowering.ObjRel
