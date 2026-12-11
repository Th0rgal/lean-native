import LeanNative.Proofs.Lowering.ObjScalar

/-!
# Track B (object lowering 10/n): scalar set shim (`ShimSSet`)

`emitCtorInitSeq` initialises each scalar field with
`call void @lean_native_rt_ctor_set_uintN(ptr dst, i32 byteCursor, iN val)`, where `byteCursor` starts at
`nObjs * 8`. `ShimSSet` is the separate clause for these calls, in the same style as `ShimProj` and
`ShimSGet`. It says the call writes the little-endian encoding of `val` at `p + 16 + off`, keeps
`nextAlloc`, and leaves every byte outside that range unchanged. `rtOracleSS` extends `rtOracleS` with
the set branches and satisfies `ShimSSet`, `ShimSGet` and `ShimOwn`.

`setBytes_clamp` links the written bytes to the `ScalarsAt` layout of `HeapMemS`: the bytes written for
`ValLL (.scalar s) (.word s bv) lv` are `encodeLE s.byteSize (s.clamp bv).toNat`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

theorem encodeLE_length : ∀ k x, (encodeLE k x).length = k
  | 0, _ => rfl
  | k + 1, x => by simp [encodeLE, encodeLE_length k]

/-- `encodeLE k` only sees `x mod 256^k`. -/
theorem encodeLE_mod : ∀ k x, encodeLE k (x % 256 ^ k) = encodeLE k x
  | 0, _ => rfl
  | k + 1, x => by
    have e : (256 : Nat) ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [encodeLE, e]
    congr 1
    · congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_mul_right_mod x 256 (256 ^ k)
    · rw [Nat.mod_mul_right_div_self, encodeLE_mod k]

/-- The scalar set shims: name ↦ (value width, byte count). -/
def scSet? : String → Option (IntWidth × Nat)
  | "lean_native_rt_ctor_set_uint8" => some (.i8, 1)
  | "lean_native_rt_ctor_set_uint16" => some (.i16, 2)
  | "lean_native_rt_ctor_set_uint32" => some (.i32, 4)
  | "lean_native_rt_ctor_set_uint64" => some (.i64, 8)
  | _ => none

/-- Model of a scalar set: write `k` little-endian bytes of `v` at `p + 16 + off`. -/
def setSc (k : Nat) (args : List LLVMVal) (σ : ByteMem) : Option ExtResult :=
  match args with
  | [.ptr p, .bits .i32 off, .bits _ v] =>
    some { dst := none, mem := σ.writeBytesAt (p.toNat + 16 + off.toNat) (encodeLE k v.toNat) }
  | _ => none

/-- `rtOracleS` plus the scalar set shims. -/
def rtOracleSS : Oracle := fun f args σ =>
  match scSet? f with
  | some (_, k) => setSc k args σ
  | none => rtOracleS f args σ

/-- **`ShimSSet oracle`**: `lean_native_rt_ctor_set_uintN p off v` writes `encodeLE s.byteSize v` at
`p + 16 + off`, keeps `nextAlloc`, and frames every disjoint byte range. -/
def ShimSSet (oracle : Oracle) : Prop :=
  ∀ σ (p : BitVec 64) off s sym w (v : BitVec w.bits), ctorSetScalarShim? s = some (sym, w) → off < 2 ^ 31 →
    ∃ σ', oracle sym [.ptr p, .bits .i32 (BitVec.ofNat 32 off), .bits w v] σ = some { dst := none, mem := σ' } ∧
      σ'.readBytesAt (p.toNat + 16 + off) s.byteSize = encodeLE s.byteSize v.toNat ∧
      σ'.nextAlloc = σ.nextAlloc ∧
      ∀ x n, rangesDisjoint (p.toNat + 16 + off) s.byteSize x n = true → σ'.readBytesAt x n = σ.readBytesAt x n

theorem set_info {s : ScalarTy} {sym : String} {w : IntWidth} (h : ctorSetScalarShim? s = some (sym, w)) :
    scSet? sym = some (w, s.byteSize) ∧ scGet? sym = none ∧ sym ≠ "llvm.trap" ∧
      ∀ args, intrinsicResult sym args = none := by
  cases s <;> simp [ctorSetScalarShim?] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    exact ⟨rfl, rfl, by decide, fun args => by unfold intrinsicResult; split <;> simp_all⟩

theorem rtOracleSS_shimSSet : ShimSSet rtOracleSS := by
  intro σ p off s sym w v hsh hoff
  obtain ⟨hss, -, -, -⟩ := set_info hsh
  have hot : (BitVec.ofNat 32 off).toNat = off := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have hlen := encodeLE_length s.byteSize v.toNat
  refine ⟨σ.writeBytesAt (p.toNat + 16 + off) (encodeLE s.byteSize v.toNat), ?_, ?_, ?_, ?_⟩
  · show (match scSet? sym with
      | some (_, k) => setSc k _ σ
      | none => rtOracleS sym _ σ) = _
    have hot' : @BitVec.toNat IntWidth.i32.bits (BitVec.ofNat 32 off) = off := hot
    simp only [hss, setSc]; rw [hot']
  · have := ByteMem.readBytesAt_writeBytesAt_same σ (p.toNat + 16 + off) (encodeLE s.byteSize v.toNat)
    rwa [hlen] at this
  · exact writeBytesAt_nextAlloc _ _ _
  · intro x n hd
    exact ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by rw [hlen]; exact hd)

theorem rtOracleSS_shimOwn : ShimOwn rtOracleSS := rtOracle_shimOwn

theorem rtOracleSS_shimSGet : ShimSGet rtOracleSS := by
  intro φ h σ a o lv off s r sym w H hv hl hoff hr hoff31 hsh
  obtain ⟨lv', horc, hrel⟩ := rtOracleS_shimSGet φ h σ a o lv off s r sym w H hv hl hoff hr hoff31 hsh
  have e : scSet? sym = none := by
    cases s <;> simp [ctorGetScalarShim?] at hsh <;> obtain ⟨rfl, rfl⟩ := hsh <;> rfl
  refine ⟨lv', ?_, hrel⟩
  show (match scSet? sym with
    | some (_, k) => setSc k _ σ
    | none => rtOracleS sym _ σ) = _
  simp only [e]; exact horc

/-- The bytes written for a source scalar `bv` (lowered as `ValLL (.scalar s) (.word s bv) lv`) are its
clamped encoding, which is exactly what `ScalarsAt` (and so `HeapMemS`) requires. -/
theorem setBytes_clamp {s : ScalarTy} {sym : String} {w : IntWidth} (hsh : ctorSetScalarShim? s = some (sym, w))
    (bv : BitVec 64) :
    encodeLE s.byteSize (BitVec.ofNat (intWidthOfScalar s).bits bv.toNat).toNat =
      encodeLE s.byteSize (s.clamp bv).toNat := by
  rw [← encodeLE_mod s.byteSize (BitVec.ofNat _ bv.toNat).toNat, ← encodeLE_mod s.byteSize (s.clamp bv).toNat]
  congr 1
  have h8 := Nat.and_two_pow_sub_one_eq_mod bv.toNat 8
  have h16 := Nat.and_two_pow_sub_one_eq_mod bv.toNat 16
  have h32 := Nat.and_two_pow_sub_one_eq_mod bv.toNat 32
  have h64 := Nat.and_two_pow_sub_one_eq_mod bv.toNat 64
  simp only [Nat.reducePow, Nat.reduceSub] at h8 h16 h32 h64
  cases s <;> simp [ctorSetScalarShim?] at hsh <;>
    simp [ScalarTy.clamp, ScalarTy.mask64, ScalarTy.byteSize, intWidthOfScalar, IntWidth.bits, BitVec.toNat_and,
      h8, h16, h32, h64]

/-- The lowered scalar field initialiser `call void @…ctor_set_uintN(ptr d, i32 off, iN v)`. -/
abbrev ssetCall (sym : String) (w : IntWidth) (dop : Operand) (off : Nat) (vop : Operand) (cc : CallingConv) :
    LLVMInstr :=
  .call none .void sym [(.ptr 0, dop), (.int .i32, .constInt .i32 (BitVec.ofNat 32 off)), (.int w, vop)] cc

/-- **Scalar set step.** Under `ShimSSet oracle`, the set call only updates memory: the field bytes at
`p + 16 + off` become `encodeLE s.byteSize v`, `nextAlloc` is kept, and disjoint bytes are framed. -/
theorem ssetCall_step {oracle : Oracle} (hS : ShimSSet oracle) (mod_ : LLVMModule) (k : Nat)
    {s : ScalarTy} {sym : String} {w : IntWidth} {p : BitVec 64} {v : BitVec w.bits} {off : Nat}
    (dop vop : Operand) (cc : CallingConv) (st : ExecState)
    (hnf : mod_.fns.find? (fun f => f.name == sym) = none) (hsh : ctorSetScalarShim? s = some (sym, w))
    (hoff : off < 2 ^ 31) (hd : evalTypedOperand st (.ptr 0) dop = .ptr p)
    (hv : evalTypedOperand st (.int w) vop = .bits w v) :
    ∃ σ', stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
        (ssetCall sym w dop off vop cc) = .inr { st with mem := σ' } ∧
      σ'.readBytesAt (p.toNat + 16 + off) s.byteSize = encodeLE s.byteSize v.toNat ∧
      σ'.nextAlloc = st.mem.nextAlloc ∧
      ∀ x n, rangesDisjoint (p.toNat + 16 + off) s.byteSize x n = true →
        σ'.readBytesAt x n = st.mem.readBytesAt x n := by
  obtain ⟨-, -, hsym, hint⟩ := set_info hsh
  obtain ⟨σ', horc, hrd, hna, hfr⟩ := hS st.mem p off s sym w v hsh hoff
  refine ⟨σ', ?_, hrd, hna, hfr⟩
  have hc : evalTypedOperand st (.int .i32) (.constInt .i32 (BitVec.ofNat 32 off)) =
      .bits .i32 (BitVec.ofNat 32 off) := rfl
  simp only [stepInstrBy, List.map, hd, hv, hc]
  simp [runCallWith, hsym, hint, hnf, horc]

end LeanNative.Proofs.Lowering.ObjRel
