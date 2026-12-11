import LeanNative.Proofs.Lowering.ObjEmit
import LeanNative.Proofs.Lowering.ObjShim

/-!
# Track B (object lowering 14/n): object primitives against the source semantics (`evalPrimOp`)

These are the `letOp` cases the object tree simulation needs. Each one starts from the source step
`evalPrimOp op args h = some r` and gives the lowered call's step together with the value relation
of `r`:
- `projObj` (`ctor_get`, under `ShimProj`);
- `projScalar` (`ctor_get_uintN`, under `ShimSGet`);
- `box .i32` / `unbox .i32` (`box_uint32` / `unbox_uint32`, under `ShimBox32`).

`rtOracleC_shimProj` adds `ShimProj` to the clauses `rtOracleC` satisfies.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

theorem rtOracleC_shimProj : ShimProj rtOracleC := rtOracle_shimProj

/-- **`projScalar` against `evalPrimOp`.** -/
theorem projScalar_prim_sim {oracle : Oracle} (hS : ShimSGet oracle) (mod_ : LLVMModule) (k : Nat)
    {φ : AddrMap} {h : Heap} {a : Addr} {lv : LLVMVal} {off : Nat} {s : ScalarTy} {rv : Val}
    {sym : String} {w : IntWidth} (r : RegName) (op : Operand) (cc : CallingConv) (st : ExecState)
    (hnf : mod_.fns.find? (fun f => f.name == sym) = none)
    (H : HeapMemS φ h st.mem) (hv : ValRel φ (.ptr a) lv) (hop : evalTypedOperand st (.ptr 0) op = lv)
    (hev : evalPrimOp (.projScalar off s) [.ptr a] h = some rv) (hoff31 : off < 2 ^ 31)
    (hsh : ctorGetScalarShim? s = some (sym, w)) :
    ∃ lv', stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
        (sgetCall r sym w op off cc) = .inr (bindReg st r lv') ∧ ValLL (.scalar s) rv lv' := by
  simp only [evalPrimOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
  obtain ⟨o, hl, hev⟩ := hev
  split at hev
  · cases hev
  rename_i hlt
  simp only [Option.bind_eq_some_iff] at hev
  obtain ⟨bv, hbv, hr⟩ := hev
  cases hr
  exact projScalar_instr_sim hS mod_ k r op cc st hnf H hv hop hl (by omega) hbv hoff31 hsh

/-- The lowered `projObj idx`: `r = call ptr @lean_native_rt_ctor_get(ptr x, i32 idx)`. -/
abbrev getCall (r : RegName) (op : Operand) (idx : Nat) (cc : CallingConv) : LLVMInstr :=
  .call (some r) (.ptr 0) "lean_native_rt_ctor_get" [(.ptr 0, op), (.int .i32, .constInt .i32 (BitVec.ofNat 32 idx))] cc

/-- **`projObj` against `evalPrimOp`.** -/
theorem projObj_prim_sim {oracle : Oracle} (hP : ShimProj oracle) (mod_ : LLVMModule) (k : Nat)
    {φ : AddrMap} {h : Heap} {a : Addr} {lv : LLVMVal} {idx : Nat} {rv : Val}
    (r : RegName) (op : Operand) (cc : CallingConv) (st : ExecState)
    (hnf : mod_.fns.find? (fun f => f.name == "lean_native_rt_ctor_get") = none)
    (H : HeapMem φ h st.mem) (hv : ValRel φ (.ptr a) lv) (hop : evalTypedOperand st (.ptr 0) op = lv)
    (hev : evalPrimOp (.projObj idx) [.ptr a] h = some rv) (hidx : idx < 2 ^ 31) :
    ∃ lv', stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
        (getCall r op idx cc) = .inr (bindReg st r lv') ∧ ValRel φ rv lv' := by
  simp only [evalPrimOp, Option.bind_eq_some_iff] at hev
  obtain ⟨o, hl, hi⟩ := hev
  obtain ⟨lv', horc, hrel⟩ := hP φ h st.mem a o lv idx rv H hv hl hi hidx
  refine ⟨lv', ?_, hrel⟩
  have hc : evalTypedOperand st (.int .i32) (.constInt .i32 (BitVec.ofNat 32 idx)) =
      .bits .i32 (BitVec.ofNat 32 idx) := rfl
  simp only [stepInstrBy, List.map, hop, hc]
  simp [runCallWith, intrinsicResult, hnf, horc]

/-- **`box .i32` against `evalPrimOp`.** The lowered call is
`r = call ptr @lean_native_rt_box_uint32(i32 x)`. -/
theorem box32_prim_sim {oracle : Oracle} (hB : ShimBox32 oracle) (mod_ : LLVMModule) (k : Nat)
    (φ : AddrMap) {h : Heap} {v rv : Val} {lv : LLVMVal} (r : RegName) (op : Operand) (cc : CallingConv)
    (st : ExecState) (hnf : mod_.fns.find? (fun f => f.name == "lean_native_rt_box_uint32") = none)
    (hv : ValLL (.scalar .i32) v lv) (hop : evalTypedOperand st (.int .i32) op = lv)
    (hev : evalPrimOp (.box .i32) [v] h = some rv) :
    ∃ lv', stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
        (.call (some r) (.ptr 0) "lean_native_rt_box_uint32" [(.int .i32, op)] cc) = .inr (bindReg st r lv') ∧
      ValRel φ rv lv' := by
  cases v with
  | word s' bv =>
    obtain ⟨rfl, rfl⟩ := hv
    simp [evalPrimOp] at hev
    obtain ⟨-, rfl⟩ := hev
    obtain ⟨lv', horc, hrel⟩ := hB.1 φ st.mem (BitVec.ofNat 32 bv.toNat)
    refine ⟨lv', ?_, ?_⟩
    · have key : oracle "lean_native_rt_box_uint32" [LLVMVal.bits IntWidth.i32 (BitVec.setWidth IntWidth.i32.bits bv)]
          st.mem = some { dst := some lv', mem := st.mem } := by
        have := horc; simp only [BitVec.ofNat_toNat] at this; exact this
      simp only [stepInstrBy, List.map, hop]
      simp [runCallWith, intrinsicResult, hnf, intWidthOfScalar]
      rw [key]
    · rw [← box32_bridge]; exact hrel
  | _ => simp [ValLL] at hv

/-- **`unbox .i32` against `evalPrimOp`.** The lowered call is
`r = call i32 @lean_native_rt_unbox_uint32(ptr x)`. -/
theorem unbox32_prim_sim {oracle : Oracle} (hB : ShimBox32 oracle) (mod_ : LLVMModule) (k : Nat)
    {φ : AddrMap} {h : Heap} {v rv : Val} {lv : LLVMVal} (r : RegName) (op : Operand) (cc : CallingConv)
    (st : ExecState) (hnf : mod_.fns.find? (fun f => f.name == "lean_native_rt_unbox_uint32") = none)
    (hv : ValRel φ v lv) (hop : evalTypedOperand st (.ptr 0) op = lv)
    (hev : evalPrimOp (.unbox .i32) [v] h = some rv) :
    ∃ lv', stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
        (.call (some r) (.int .i32) "lean_native_rt_unbox_uint32" [(.ptr 0, op)] cc) = .inr (bindReg st r lv') ∧
      ValLL (.scalar .i32) rv lv' := by
  cases v with
  | imm n =>
    simp [evalPrimOp] at hev
    obtain ⟨-, rfl⟩ := hev
    have horc := hB.2 φ st.mem n lv hv
    refine ⟨.bits .i32 (BitVec.ofNat 32 n), ?_, rfl, by rw [unbox32_bridge n]; rfl⟩
    simp only [stepInstrBy, List.map, hop]
    simp [runCallWith, intrinsicResult, hnf, horc]
  | ptr c => obtain ⟨p, hp, rfl⟩ := hv; simp [evalPrimOp] at hev
  | word s bv => obtain ⟨p, hp, -⟩ := hv; exact absurd hp id
  | unit => obtain ⟨p, hp, rfl⟩ := hv; simp [evalPrimOp] at hev

end LeanNative.Proofs.Lowering.ObjRel
