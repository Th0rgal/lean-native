import LeanNative.Proofs.Lowering.ObjDec
import LeanNative.Proofs.Lowering.LowerValue

/-!
# Track B (object lowering 9/n): scalar-field region and the scalar `ctor_get` clause

`HeapMem` (#182) covers each cell's `rc` word, length word and object fields
(`objSize o = 16 + 8·|objs|`). Constructor **scalar** fields follow the object fields:
`lean_native_rt_ctor_get_uintN(x, off)` reads at byte offset `off` from the start of the fields, with
`off ≥ 8·|objs|`.

`HeapMemS` extends `HeapMem` compatibly. Its first component is `HeapMem` itself, so every
`HeapMem` lemma applies. On top of that it adds:
- for each cell, the full footprint `objSizeS o = objSize o + scBytes o.scalars` (bounds, below
  `nextAlloc`, pairwise disjoint);
- the scalar bytes: each `(s, bv)` stored as `s.byteSize` little-endian bytes of `s.clamp bv`.

`ShimSGet` is the scalar-get clause, kept separate from `ShimOwn`/`ShimProj`. `rtOracleS` extends
`rtOracle` with the four get shims (every other symbol goes to `rtOracle` unchanged) and satisfies it
(`rtOracleS_shimSGet`).
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

/-- `k` little-endian bytes of `x`. -/
def encodeLE : Nat → Nat → List MemByte
  | 0, _ => []
  | k + 1, x => .init (BitVec.ofNat 8 x) :: encodeLE k (x / 256)

/-- Decode initialized little-endian bytes. -/
def decodeLE : List MemByte → Option Nat
  | [] => some 0
  | .init b :: rest => (decodeLE rest).map fun r => b.toNat + 256 * r
  | .poisonByte :: _ => none

theorem decodeLE_encodeLE : ∀ k x, decodeLE (encodeLE k x) = some (x % 256 ^ k)
  | 0, x => by simp [encodeLE, decodeLE, Nat.mod_one]
  | k + 1, x => by
    simp only [encodeLE, decodeLE, decodeLE_encodeLE k (x / 256), Option.map_some, Option.some.injEq,
      BitVec.toNat_ofNat]
    rw [show (256 : Nat) ^ (k + 1) = 256 * 256 ^ k from by rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul]

/-- Total byte size of a scalar payload. -/
def scBytes : List (ScalarTy × BitVec 64) → Nat
  | [] => 0
  | (s, _) :: rest => s.byteSize + scBytes rest

/-- Full footprint of a cell, including its scalar payload. -/
def objSizeS (o : HeapObj) : Nat := objSize o + scBytes o.scalars

/-- The scalar payload `scs` is stored from `base` on. -/
def ScalarsAt (σ : ByteMem) : Nat → List (ScalarTy × BitVec 64) → Prop
  | _, [] => True
  | base, (s, bv) :: rest =>
    σ.readBytesAt base s.byteSize = encodeLE s.byteSize (s.clamp bv).toNat ∧ ScalarsAt σ (base + s.byteSize) rest

/-- **`HeapMem` with scalar fields.** Its first component is `HeapMem`. -/
def HeapMemS (φ : AddrMap) (h : Heap) (σ : ByteMem) : Prop :=
  HeapMem φ h σ ∧
  (∀ a o, h.lookup? a = some o → φ a + objSizeS o < 2 ^ 63 ∧ φ a + objSizeS o ≤ σ.nextAlloc ∧
      ScalarsAt σ (φ a + 16 + 8 * o.objs.length) o.scalars) ∧
  (∀ a b oa ob, h.lookup? a = some oa → h.lookup? b = some ob → a ≠ b →
      rangesDisjoint (φ a) (objSizeS oa) (φ b) (objSizeS ob) = true)

theorem scalarsAt_lookup {σ : ByteMem} : ∀ (scs : List (ScalarTy × BitVec 64)) (base off : Nat) (s : ScalarTy)
    (r : BitVec 64), ScalarsAt σ base scs → lookupScalarAtByte? off s scs = some r →
    ∃ bv, r = s.clamp bv ∧ σ.readBytesAt (base + off) s.byteSize = encodeLE s.byteSize (s.clamp bv).toNat
  | [], _, _, _, _, _, hl => by simp [lookupScalarAtByte?] at hl
  | (s', bv) :: rest, base, off, s, r, ⟨hr, hrest⟩, hl => by
    cases off with
    | zero =>
      simp only [lookupScalarAtByte?] at hl
      by_cases hs : s' = s
      · subst hs
        simp at hl
        exact ⟨bv, hl.2.symm, by simpa using hr⟩
      · simp at hl
        have hb := hl.1
        exact absurd hb (by revert hs; cases s' <;> cases s <;> decide)
    | succ off =>
      simp only [lookupScalarAtByte?] at hl
      by_cases hw : off + 1 < s'.byteSize
      · simp [hw] at hl
      · simp only [hw, ite_false] at hl
        obtain ⟨bv', h1, h2⟩ := scalarsAt_lookup rest (base + s'.byteSize) _ s r hrest hl
        refine ⟨bv', h1, ?_⟩
        rw [show base + (off + 1) = base + s'.byteSize + (off + 1 - s'.byteSize) by omega]
        exact h2

theorem scalarsAt_transfer {σ σ' : ByteMem} : ∀ (scs : List (ScalarTy × BitVec 64)) (base : Nat),
    ScalarsAt σ base scs →
    (∀ x n, base ≤ x → x + n ≤ base + scBytes scs → σ'.readBytesAt x n = σ.readBytesAt x n) →
    ScalarsAt σ' base scs
  | [], _, _, _ => trivial
  | (s, bv) :: rest, base, ⟨hr, hrest⟩, hf => by
    refine ⟨by rw [hf base s.byteSize (Nat.le_refl _) (by simp only [scBytes] at *; omega)]; exact hr,
      scalarsAt_transfer rest _ hrest (fun x n hx hn => hf x n (by omega) (by simp only [scBytes] at *; omega))⟩

/-- **Frame for `HeapMemS`.** Suppose a step keeps `HeapMem` for `h'`, keeps each surviving cell's
field count and scalars, leaves bytes outside the live `objSize` regions of `h` unchanged (the
`ShimOwn` frame clauses), and does not lower `nextAlloc`. Then it keeps `HeapMemS`. -/
theorem heapMemS_frame {φ : AddrMap} {h h' : Heap} {σ σ' : ByteMem} (HS : HeapMemS φ h σ) (H' : HeapMem φ h' σ')
    (hsub : ∀ b o', h'.lookup? b = some o' →
      ∃ o, h.lookup? b = some o ∧ o'.objs.length = o.objs.length ∧ o'.scalars = o.scalars)
    (hfr : ∀ x n, Outside φ h x n → σ'.readBytesAt x n = σ.readBytesAt x n)
    (hna : σ.nextAlloc ≤ σ'.nextAlloc) : HeapMemS φ h' σ' := by
  obtain ⟨-, HS2, HS3⟩ := HS
  have hsz : ∀ o' o : HeapObj, o'.objs.length = o.objs.length → o'.scalars = o.scalars →
      objSizeS o' = objSizeS o := by
    intro o' o h1 h2; simp only [objSizeS, objSize, h1, h2]
  refine ⟨H', fun b o' hb => ?_, fun b c ob' oc' hb hc hbc => ?_⟩
  · obtain ⟨o, hl, e1, e2⟩ := hsub b o' hb
    obtain ⟨hlt, hle, hsc⟩ := HS2 b o hl
    rw [hsz o' o e1 e2, e1, e2]
    refine ⟨hlt, Nat.le_trans hle hna, scalarsAt_transfer _ _ hsc (fun x n hx hn => hfr x n ?_)⟩
    intro c oc hc
    by_cases hcb : c = b
    · subst hcb
      rw [hl] at hc; cases hc
      unfold rangesDisjoint objSize; simp only [decide_eq_true_eq]; omega
    · have hd := HS3 c b oc o hc hl hcb
      unfold objSizeS objSize at hd
      unfold objSize
      exact disj_sub hd (Nat.le_refl _) (by omega) (by omega) (by omega)
  · obtain ⟨ob, hlb, eb1, eb2⟩ := hsub b ob' hb
    obtain ⟨oc, hlc, ec1, ec2⟩ := hsub c oc' hc
    rw [hsz ob' ob eb1 eb2, hsz oc' oc ec1 ec2]
    exact HS3 b c ob oc hlb hlc hbc

/-- The scalar get shims: name ↦ (result width, byte count). -/
def scGet? : String → Option (IntWidth × Nat)
  | "lean_native_rt_ctor_get_uint8" => some (.i8, 1)
  | "lean_native_rt_ctor_get_uint16" => some (.i16, 2)
  | "lean_native_rt_ctor_get_uint32" => some (.i32, 4)
  | "lean_native_rt_ctor_get_uint64" => some (.i64, 8)
  | _ => none

/-- Model of a scalar get: read `k` bytes at `p + 16 + off`. -/
def getSc (w : IntWidth) (k : Nat) (args : List LLVMVal) (σ : ByteMem) : Option ExtResult :=
  match args with
  | [.ptr p, .bits .i32 off] =>
    (decodeLE (σ.readBytesAt (p.toNat + 16 + off.toNat) k)).map
      fun x => { dst := some (.bits w (BitVec.ofNat w.bits x)), mem := σ }
  | _ => none

theorem getSc_eq (w : IntWidth) (k : Nat) (p : BitVec 64) (off : Nat) (σ : ByteMem) :
    getSc w k [.ptr p, .bits .i32 (BitVec.ofNat 32 off)] σ =
      (decodeLE (σ.readBytesAt (p.toNat + 16 + (BitVec.ofNat 32 off).toNat) k)).map
        fun x => { dst := some (.bits w (BitVec.ofNat w.bits x)), mem := σ } := rfl

/-- `rtOracle` plus the scalar get shims. -/
def rtOracleS : Oracle := fun f args σ =>
  match scGet? f with
  | some (w, k) => getSc w k args σ
  | none => rtOracle f args σ

/-- **`ShimSGet oracle`**: `lean_native_rt_ctor_get_uintN x off` returns the scalar field the heap's
`projScalar off s` reads, related by `ValLL`, and leaves memory unchanged. -/
def ShimSGet (oracle : Oracle) : Prop :=
  ∀ φ h σ a o lv off s r sym w, HeapMemS φ h σ → ValRel φ (.ptr a) lv → h.lookup? a = some o →
    o.objs.length * 8 ≤ off → lookupScalarAtByte? (off - o.objs.length * 8) s o.scalars = some r →
    off < 2 ^ 31 → ctorGetScalarShim? s = some (sym, w) →
    ∃ lv', oracle sym [lv, .bits .i32 (BitVec.ofNat 32 off)] σ = some { dst := some lv', mem := σ } ∧
      ValLL (.scalar s) (.word s r) lv'

theorem shim_info {s : ScalarTy} {sym : String} {w : IntWidth} (h : ctorGetScalarShim? s = some (sym, w)) :
    scGet? sym = some (w, s.byteSize) ∧ w = intWidthOfScalar s ∧ 256 ^ s.byteSize = 2 ^ w.bits := by
  cases s <;> simp [ctorGetScalarShim?] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    exact ⟨rfl, rfl, rfl⟩

theorem ofNat_mod_pow (n y : Nat) : BitVec.ofNat n (y % 2 ^ n) = BitVec.ofNat n y := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

/-- **`rtOracleS` satisfies `ShimSGet`.** -/
theorem rtOracleS_shimSGet : ShimSGet rtOracleS := by
  intro φ h σ a o lv off s r sym w H hv hl hoff hr hoff31 hsh
  obtain ⟨p, rfl, rfl⟩ := hv
  obtain ⟨ht, -⟩ := toNat_ptr H.1 hl
  have hot : (BitVec.ofNat 32 off).toNat = off := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  obtain ⟨hsg, rfl, hpow⟩ := shim_info hsh
  obtain ⟨-, -, hS⟩ := H.2.1 a o hl
  obtain ⟨bv, rfl, hrd⟩ := scalarsAt_lookup _ _ _ s r hS hr
  have haddr : φ a + 16 + off = φ a + 16 + 8 * o.objs.length + (off - o.objs.length * 8) := by omega
  refine ⟨_, ?_, rfl, rfl⟩
  show (match scGet? sym with
    | some (w, k) => getSc w k _ σ
    | none => rtOracle sym _ σ) = _
  simp only [hsg]
  rw [getSc_eq, ht, hot, haddr, hrd, decodeLE_encodeLE, Option.map_some, hpow, ofNat_mod_pow]

/-- `rtOracleS` is `rtOracle` on every non-scalar-get symbol, so it still satisfies `ShimOwn`. -/
theorem rtOracleS_shimOwn : ShimOwn rtOracleS := rtOracle_shimOwn

theorem sget_sym {s : ScalarTy} {sym : String} {w : IntWidth} (h : ctorGetScalarShim? s = some (sym, w)) :
    sym ≠ "llvm.trap" ∧ ∀ args, intrinsicResult sym args = none := by
  cases s <;> simp [ctorGetScalarShim?] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    exact ⟨by decide, fun args => by unfold intrinsicResult; split <;> simp_all⟩

/-- The lowered `projScalar off s`: `r = call iN @lean_native_rt_ctor_get_uintN(ptr x, i32 off)`. -/
abbrev sgetCall (r : RegName) (sym : String) (w : IntWidth) (op : Operand) (off : Nat) (cc : CallingConv) :
    LLVMInstr :=
  .call (some r) (.int w) sym [(.ptr 0, op), (.int .i32, .constInt .i32 (BitVec.ofNat 32 off))] cc

/-- **`projScalar` simulation.** Under `ShimSGet oracle`, the get call binds `r` to an LLVM value
related by `ValLL` to the heap's `projScalar` result, with memory unchanged. -/
theorem projScalar_instr_sim {oracle : Oracle} (hS : ShimSGet oracle) (mod_ : LLVMModule) (k : Nat)
    {φ : AddrMap} {h : Heap} {a : Addr} {o : HeapObj} {lv : LLVMVal} {off : Nat} {s : ScalarTy}
    {rv : BitVec 64} {sym : String} {w : IntWidth} (r : RegName) (op : Operand) (cc : CallingConv) (st : ExecState)
    (hnf : mod_.fns.find? (fun f => f.name == sym) = none)
    (H : HeapMemS φ h st.mem) (hv : ValRel φ (.ptr a) lv) (hop : evalTypedOperand st (.ptr 0) op = lv)
    (hl : h.lookup? a = some o) (hoff : o.objs.length * 8 ≤ off)
    (hr : lookupScalarAtByte? (off - o.objs.length * 8) s o.scalars = some rv) (hoff31 : off < 2 ^ 31)
    (hsh : ctorGetScalarShim? s = some (sym, w)) :
    ∃ lv', stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
        (sgetCall r sym w op off cc) = .inr (bindReg st r lv') ∧ ValLL (.scalar s) (.word s rv) lv' := by
  obtain ⟨hsym, hint⟩ := sget_sym hsh
  obtain ⟨lv', horc, hrel⟩ := hS φ h st.mem a o lv off s rv sym w H hv hl hoff hr hoff31 hsh
  refine ⟨lv', ?_, hrel⟩
  have hc : evalTypedOperand st (.int .i32) (.constInt .i32 (BitVec.ofNat 32 off)) =
      .bits .i32 (BitVec.ofNat 32 off) := rfl
  simp only [stepInstrBy, List.map, hop, hc]
  simp [runCallWith, hsym, hint, hnf, horc]

end LeanNative.Proofs.Lowering.ObjRel
