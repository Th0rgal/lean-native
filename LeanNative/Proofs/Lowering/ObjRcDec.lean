import LeanNative.Proofs.Lowering.ObjDec

/-!
# Track B (object lowering 7/n): `rcDec` instruction simulation under `ShimOwn`

`rcDec x n` on an obj variable lowers to `n` copies of `call void @lean_native_rt_dec(ptr x)`.
Executed with any oracle satisfying `ShimOwn`, these copies match the heap's `n` unit decrements
(`decSteps`, equal to `heapRcDec h v n` for `n ≥ 1` under `KeysNodup` by `heapRcDec_eq_decSteps`).

The `dec` clause has side conditions (`RcBound h`, `h.cells.length ≤ decFuel`). They must hold
again before every copy, so the invariant carried here is `HeapMem ∧ RcBound ∧ KeysNodup ∧
cells.length ≤ decFuel`:
- `RcBound` is re-established by the lockstep simulation `memDec_sim`;
- `KeysNodup` by `heapRcDec_keeps_nodup`;
- the length bound by `heapRcDec_length_le` (decrements never add cells).
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Proofs.Lowering.RcSplit LeanNative.Proofs.Passes.HeapRename

/-- Decrement runs never add cells (given distinct keys, which they also preserve). -/
theorem heapRcDec_length_le (N f : Nat) :
    (∀ h v n r, heapRcDecAux f h v n = some r → KeysNodup h ∧ h.cells.length ≤ N →
      KeysNodup r ∧ r.cells.length ≤ N) ∧
    (∀ vs h r, heapRcDecList f h vs = some r → KeysNodup h ∧ h.cells.length ≤ N →
      KeysNodup r ∧ r.cells.length ≤ N) :=
  heapRcDec_preserves (fun h => KeysNodup h ∧ h.cells.length ≤ N)
    (fun h b o o' hb ⟨hk, hN⟩ => by
      refine ⟨?_, by rw [length_writeCell_live hk hb]; exact hN⟩
      unfold KeysNodup at hk ⊢
      simp only [Heap.writeCell, List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp [List.mem_map, List.mem_filter]
      · exact (List.filter_sublist.map Prod.fst).nodup hk)
    (fun h b o _ ⟨hk, hN⟩ => by
      refine ⟨?_, Nat.le_trans (List.length_filter_le _ _) hN⟩
      unfold KeysNodup at hk ⊢
      exact (List.filter_sublist.map Prod.fst).nodup hk) f

/-- One `call void @lean_native_rt_dec(ptr x)`. -/
abbrev decCall (op : Operand) (cc : CallingConv) : LLVMInstr :=
  .call none .void "lean_native_rt_dec" [(.ptr 0, op)] cc

/-- **`rcDec` simulation.** Under a `ShimOwn` oracle, `n` dec calls implement `decSteps v n`. They
preserve `HeapMem` and the `dec` side conditions, and leave registers and globals unchanged. -/
theorem rcDec_instrs_sim {oracle : Oracle} (hS : ShimOwn oracle) (mod_ : LLVMModule) (k : Nat)
    (hnf : mod_.fns.find? (fun f => f.name == "lean_native_rt_dec") = none) (op : Operand) (cc : CallingConv)
    (φ : AddrMap) (v : Val) (lv : LLVMVal) (hv : ValRel φ v lv) :
    ∀ n h st h', HeapMem φ h st.mem → RcBound h → KeysNodup h → h.cells.length ≤ decFuel →
      (∀ s : ExecState, s.regs = st.regs → s.globals = st.globals → evalTypedOperand s (.ptr 0) op = lv) →
      decSteps v n h = some h' →
      ∃ st', execInstrsBy (fun s d c r g a => runCallWith mod_ (k + 1) s d c r g a oracle) st
          (List.replicate n (decCall op cc)) = .inr st' ∧
        HeapMem φ h' st'.mem ∧ RcBound h' ∧ KeysNodup h' ∧ h'.cells.length ≤ decFuel ∧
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
      obtain ⟨σ1, horc, H1⟩ := hS.2.1 φ h st.mem v lv h1 H hb hlen hv hd
      obtain ⟨-, -, -, hb1, -⟩ := (memDec_sim φ h.cells.length decFuel hlen).1 h st.mem v h1 H hb hvb hd
      obtain ⟨hk1, hlen1⟩ := (heapRcDec_length_le decFuel _).1 h v 1 h1 hd ⟨hk, hlen⟩
      have hev0 := hev st rfl rfl
      obtain ⟨st', hx, H', hb', hk', hlen', hr, hg⟩ := ih h1 { st with mem := σ1 } h' H1 hb1 hk1 hlen1
        (fun s hr hg => hev s hr hg) hs
      refine ⟨st', ?_, H', hb', hk', hlen', hr, hg⟩
      rw [List.replicate_succ, execInstrsBy]
      have hstep : stepInstrBy (fun s d c r g a => runCallWith mod_ (k + 1) s d c r g a oracle) st (decCall op cc) =
          .inr { st with mem := σ1 } := by
        simp only [decCall, stepInstrBy, List.map, hev0]
        simp [runCallWith, intrinsicResult, hnf, horc]
      rw [hstep]
      exact hx

end LeanNative.Proofs.Lowering.ObjRel
