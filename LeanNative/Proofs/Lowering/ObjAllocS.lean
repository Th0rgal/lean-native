import LeanNative.Proofs.Lowering.ObjScalarSet
import LeanNative.Proofs.Lowering.ObjAlloc

/-!
# Track B (object lowering 11/n): allocation that reserves the scalar region (`ShimAllocS`)

`emitCtorInitSeq` calls `alloc_ctor(tag, nObjs, totalScalarBytes)`. `rtOracle`'s alloc branch ignores
the third argument and reserves only `8 + 8k` bytes. The `<lean/lean.h>` header has i32 RC at +0,
unconstrained `m_cs_sz` at +4..+5, object count at +6 and tag at +7. Scalar sets could land above
`nextAlloc`. `ShimAllocS` is the strengthened clause for cells with scalar fields. It states that the
fresh region `[a, a + 8 + 8k + sz)` is bounded, lies below `σ'.nextAlloc`, is disjoint from every
live `objSizeS` region, and that `HeapMemS` is kept. `rtOracleA` (a bump allocator that honours `sz`, on
top of `rtOracleSS`) satisfies it, as well as `ShimSGet` and `ShimSSet`.

`heapMemS_frame_below`: any step that grows `nextAlloc` and leaves the bytes below the old `nextAlloc`
unchanged keeps `HeapMemS`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

theorem heapMemS_frame_below {φ : AddrMap} {h : Heap} {σ σ' : ByteMem} (HS : HeapMemS φ h σ)
    (hna : σ.nextAlloc ≤ σ'.nextAlloc)
    (hread : ∀ q n, q + n ≤ σ.nextAlloc → σ'.readBytesAt q n = σ.readBytesAt q n) : HeapMemS φ h σ' := by
  obtain ⟨H, HS2, HS3⟩ := HS
  refine ⟨heapMem_frame H hna hread, fun a o hl => ?_, HS3⟩
  obtain ⟨hlt, hle, hsc⟩ := HS2 a o hl
  refine ⟨hlt, Nat.le_trans hle hna, scalarsAt_transfer _ _ hsc (fun x n hx hn => hread x n ?_)⟩
  unfold objSizeS objSize at hle; omega

/-- **Alloc clause for cells with scalar fields.** -/
def ShimAllocS (oracle : Oracle) : Prop :=
  ∀ φ h σ (tag k sz : BitVec 32), HeapMemS φ h σ → tag.toNat < 2 ^ 8 →
    σ.nextAlloc + 16 + 8 * k.toNat + sz.toNat < 2 ^ 63 →
    ∃ σ' a, oracle "lean_native_rt_alloc_ctor" [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] σ =
        some { dst := some (.ptr (BitVec.ofNat 64 a)), mem := σ' } ∧
      HeapMemS φ h σ' ∧ a % 8 = 0 ∧ 0 < a ∧ a + (8 + 8 * k.toNat + sz.toNat) < 2 ^ 63 ∧
      a + (8 + 8 * k.toNat + sz.toNat) ≤ σ'.nextAlloc ∧
      (∀ b o, h.lookup? b = some o →
        rangesDisjoint (φ b) (objSizeS o) a (8 + 8 * k.toNat + sz.toNat) = true) ∧
      ∃ mid, σ'.readBytesAt a 8 = bytes8 (hdrWord 1 k.toNat tag.toNat mid)

/-- `allocMem` with the scalar region reserved as well. -/
def allocMemS (σ : ByteMem) (k tag sz : Nat) : ByteMem :=
  { allocMem σ k tag with nextAlloc := allocBase σ + 8 + 8 * k + sz }

/-- `rtOracleSS` with an alloc branch that honours the scalar byte count. -/
def rtOracleA : Oracle := fun f args σ =>
  if f = "lean_native_rt_alloc_ctor" then
    match args with
    | [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] =>
      some { dst := some (.ptr (BitVec.ofNat 64 (allocBase σ))), mem := allocMemS σ k.toNat tag.toNat sz.toNat }
    | _ => none
  else rtOracleSS f args σ

theorem rtOracleA_shimAllocS : ShimAllocS rtOracleA := by
  intro φ h σ tag k sz H _ hroom
  have hab : σ.nextAlloc < allocBase σ := by unfold allocBase; omega
  have hab' : allocBase σ ≤ σ.nextAlloc + 8 := by unfold allocBase; omega
  have hlen := bytes8_length (freshHeader σ k.toNat tag.toNat)
  have hc : (allocMemS σ k.toNat tag.toNat sz.toNat).cells = (allocMem σ k.toNat tag.toNat).cells := by
    unfold allocMemS; exact rfl
  have hrd : ∀ q n, (allocMemS σ k.toNat tag.toNat sz.toNat).readBytesAt q n =
      (allocMem σ k.toNat tag.toNat).readBytesAt q n :=
    fun q n => readBytesAt_cells (allocMem σ k.toNat tag.toNat)
      (allocMemS σ k.toNat tag.toNat sz.toNat) hc q n
  have hnext : (allocMemS σ k.toNat tag.toNat sz.toNat).nextAlloc =
      allocBase σ + 8 + 8 * k.toNat + sz.toNat := by simp only [allocMemS]
  have hlt : allocBase σ + 8 + 8 * k.toNat + sz.toNat < 2 ^ 63 := by omega
  refine ⟨allocMemS σ k.toNat tag.toNat sz.toNat, allocBase σ, by simp [rtOracleA]; rfl,
    ?_, by unfold allocBase; omega, by unfold allocBase; omega, by omega,
    by rw [hnext]; omega, ?_, ?_⟩
  · apply heapMemS_frame_below H (by rw [hnext]; omega)
    intro q n hq
    rw [hrd]; simp only [allocMem]
    rw [ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by
          rw [hlen]; unfold rangesDisjoint; simp; omega)]
    exact readBytesAt_cells σ { σ with nextAlloc := allocBase σ + 8 + 8 * k.toNat } rfl q n
  · intro b o hb
    have := (H.2.1 b o hb).2.1
    unfold rangesDisjoint; simp; omega
  · refine ⟨blockMid σ (allocBase σ), ?_⟩
    rw [hrd]; simp only [allocMem]
    rw [← hlen, ByteMem.readBytesAt_writeBytesAt_same]
    rfl

theorem rtOracleA_shimSGet : ShimSGet rtOracleA := by
  intro φ h σ a o lv off s r sym w H hv hl hoff hr hoff31 hsh
  obtain ⟨lv', horc, hrel⟩ := rtOracleSS_shimSGet φ h σ a o lv off s r sym w H hv hl hoff hr hoff31 hsh
  have e : sym ≠ "lean_native_rt_alloc_ctor" := by
    cases s <;> simp [ctorGetScalarShim?] at hsh <;> obtain ⟨rfl, rfl⟩ := hsh <;> decide
  exact ⟨lv', by simp only [rtOracleA, e, ite_false]; exact horc, hrel⟩

theorem rtOracleA_shimSSet : ShimSSet rtOracleA := by
  intro σ p off s sym w v hsh hoff
  obtain ⟨σ', horc, hrest⟩ := rtOracleSS_shimSSet σ p off s sym w v hsh hoff
  have e : sym ≠ "lean_native_rt_alloc_ctor" := by
    cases s <;> simp [ctorSetScalarShim?] at hsh <;> obtain ⟨rfl, rfl⟩ := hsh <;> decide
  exact ⟨σ', by simp only [rtOracleA, e, ite_false]; exact horc, hrest⟩

theorem allocMemS_below (σ : ByteMem) (k tag sz q n : Nat) (hq : q + n ≤ σ.nextAlloc) :
    (allocMemS σ k tag sz).readBytesAt q n = σ.readBytesAt q n := by
  have hab : σ.nextAlloc < allocBase σ := by unfold allocBase; omega
  rw [readBytesAt_cells (allocMem σ k tag) (allocMemS σ k tag sz) (by unfold allocMemS; exact rfl) q n]; simp only [allocMem]
  rw [ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by
        rw [bytes8_length]; unfold rangesDisjoint; simp; omega)]
  exact readBytesAt_cells σ { σ with nextAlloc := allocBase σ + 8 + 8 * k } rfl q n

/-- `rtOracleA` still satisfies every `ShimOwn` clause, so a single oracle witnesses
`ShimOwn ∧ ShimAllocS ∧ ShimSGet ∧ ShimSSet`. -/
theorem rtOracleA_shimOwn : ShimOwn rtOracleA := by
  obtain ⟨c1, c2, -, c4, c5, c6, c7, -⟩ := rtOracle_shimOwn
  refine ⟨c1, c2, ?_, c4, c5, c6, c7, ?_⟩
  · intro φ h σ tag k sz H
    have hab : σ.nextAlloc < allocBase σ := by unfold allocBase; omega
    have hlen := bytes8_length (freshHeader σ k.toNat tag.toNat)
    refine ⟨allocMemS σ k.toNat tag.toNat sz.toNat, allocBase σ, by simp [rtOracleA],
      heapMem_frame H (by show σ.nextAlloc ≤ allocBase σ + 8 + 8 * k.toNat + sz.toNat; omega)
        (allocMemS_below σ _ _ _), by unfold allocBase; omega, by unfold allocBase; omega, ?_, ?_⟩
    · intro b o hb
      have := H.2.2.2 b o hb
      unfold rangesDisjoint; simp; omega
    · refine ⟨blockMid σ (allocBase σ), ?_⟩
      rw [readBytesAt_cells (allocMem σ k.toNat tag.toNat)
        (allocMemS σ k.toNat tag.toNat sz.toNat) (by unfold allocMemS; exact rfl)]; simp only [allocMem]
      rw [← hlen, ByteMem.readBytesAt_writeBytesAt_same]
      rfl
  · intro φ h σ tag k sz r _ ho x n hx
    simp only [rtOracleA, ite_true, Option.some.injEq] at ho
    subst ho
    exact allocMemS_below σ _ _ _ x n hx

/-- **Scalar-only allocation re-establishes `HeapMemS` under `φ[h.nextAddr ↦ a]`.** Take the memory after
the alloc call and the scalar initialisers, with the fresh region `[a, a + 8 + scBytes scs)` bounded,
below `nextAlloc`, disjoint from every live `objSizeS` region, carrying the header, and holding the
scalar payload in the `ScalarsAt` layout. Then `heapAlloc h tag [] scs` is related, and `PtrsBelow`
is kept. -/
theorem heapMemS_alloc_nil {φ : AddrMap} {h h' : Heap} {σ : ByteMem} {a tag : Nat}
    {scs : List (ScalarTy × BitVec 64)} {v : Val}
    (HS : HeapMemS φ h σ) (hP : PtrsBelow h) (h8 : a % 8 = 0) (hpos : 0 < a)
    (hlt : a + (8 + scBytes scs) < 2 ^ 63) (hna : a + (8 + scBytes scs) ≤ σ.nextAlloc)
    (hdisj : ∀ b o, h.lookup? b = some o → rangesDisjoint (φ b) (objSizeS o) a (8 + scBytes scs) = true)
    (htag : tag < 2 ^ 8)
    (hrc : ∃ mid, σ.readBytesAt a 8 = bytes8 (hdrWord 1 0 tag mid))
    (hsc : ScalarsAt σ (a + 8) scs) (hal : heapAlloc h tag [] scs = some (v, h')) :
    v = .ptr h.nextAddr ∧ HeapMemS (extendφ φ h.nextAddr a) h' σ ∧ PtrsBelow h' ∧
      h'.nextAddr = h.nextAddr + 1 ∧ (∀ b, b < h.nextAddr → extendφ φ h.nextAddr a b = φ b) := by
  obtain ⟨H, HS2, HS3⟩ := HS
  have hdisj0 : ∀ b o, h.lookup? b = some o → rangesDisjoint (φ b) (objSize o) a 8 = true := by
    intro b o hb
    have := hdisj b o hb
    unfold rangesDisjoint objSizeS at this; unfold rangesDisjoint
    simp only [decide_eq_true_eq] at this ⊢; omega
  obtain ⟨hv, H', hP', hnx, hag⟩ :=
    heapMem_alloc_nil (scs := scs) (tag := tag) H hP h8 hpos (by omega) htag (by omega) hdisj0 hrc hal
  refine ⟨hv, ⟨H', ?_, ?_⟩, hP', hnx, hag⟩ <;>
    simp only [heapAlloc, List.all_nil, Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq,
      Prod.mk.injEq] at hal <;> obtain ⟨rfl, rfl⟩ := hal
  · have hφn : extendφ φ h.nextAddr a h.nextAddr = a := by simp [extendφ]
    have hφo : ∀ b, b ≠ h.nextAddr → extendφ φ h.nextAddr a b = φ b := fun b hb => by simp [extendφ, hb]
    have hL := lookup_alloc h { rc := 1, tag := tag, objs := [], scalars := scs } (Nat.le_refl 1)
    intro b o hb
    rcases (hL b o).1 hb with ⟨rfl, rfl⟩ | ⟨hne, hb⟩
    · rw [hφn]; simp only [objSizeS, objSize, List.length_nil, Nat.mul_zero, Nat.add_zero]
      exact ⟨by omega, by omega, hsc⟩
    · rw [hφo b hne]; exact HS2 b o hb
  · have hφn : extendφ φ h.nextAddr a h.nextAddr = a := by simp [extendφ]
    have hφo : ∀ b, b ≠ h.nextAddr → extendφ φ h.nextAddr a b = φ b := fun b hb => by simp [extendφ, hb]
    have hL := lookup_alloc h { rc := 1, tag := tag, objs := [], scalars := scs } (Nat.le_refl 1)
    have hsz : objSizeS { rc := 1, tag := tag, objs := [], scalars := scs } = 8 + scBytes scs := by
      simp [objSizeS, objSize]
    intro b c ob oc hb hc hbc
    rcases (hL b ob).1 hb with ⟨rfl, rfl⟩ | ⟨hbn, hb⟩ <;>
      rcases (hL c oc).1 hc with ⟨rfl, rfl⟩ | ⟨hcn, hc⟩
    · exact absurd rfl hbc
    · rw [hφn, hφo c hcn, hsz]; exact disj_comm (hdisj c oc hc)
    · rw [hφn, hφo b hbn, hsz]; exact hdisj b ob hb
    · rw [hφo b hbn, hφo c hcn]; exact HS3 b c ob oc hb hc hbc

/-! ## The scalar initialiser loop -/

theorem setBytes_clamp_w {s : ScalarTy} {sym : String} {w : IntWidth} (hsh : ctorSetScalarShim? s = some (sym, w))
    (bv : BitVec 64) :
    encodeLE s.byteSize (BitVec.ofNat w.bits bv.toNat).toNat = encodeLE s.byteSize (s.clamp bv).toNat := by
  have hw : w = intWidthOfScalar s := by
    cases s <;> simp [ctorSetScalarShim?] at hsh <;> rw [← hsh.2] <;> rfl
  subst hw; exact setBytes_clamp hsh bv

/-- The oracle runs of `emitCtorInitSeq`'s scalar loop: `ctor_set_uintN(p, off, bv)` for each scalar, with
`off` advancing by `s.byteSize`. -/
def SetsRun (oracle : Oracle) (p : BitVec 64) : Nat → List (ScalarTy × BitVec 64) → ByteMem → ByteMem → Prop
  | _, [], σ, σ' => σ' = σ
  | off, (s, bv) :: rest, σ, σ' => ∃ sym w σ1, ctorSetScalarShim? s = some (sym, w) ∧
      oracle sym [.ptr p, .bits .i32 (BitVec.ofNat 32 off), .bits w (BitVec.ofNat w.bits bv.toNat)] σ =
        some { dst := none, mem := σ1 } ∧ SetsRun oracle p (off + s.byteSize) rest σ1 σ'

/-- **Scalar loop lays out `ScalarsAt`.** Under `ShimSSet oracle`, the run of scalar sets starting at
byte offset `off` leaves the scalar payload in the `ScalarsAt` layout (clamped little-endian) at
`p + 8 + off`, keeps `nextAlloc`, and frames every byte outside `[p + 8 + off, … + scBytes scs)`. -/
theorem setsRun_scalarsAt {oracle : Oracle} (hS : ShimSSet oracle) (p : BitVec 64) :
    ∀ (scs : List (ScalarTy × BitVec 64)) (off : Nat) (σ σ' : ByteMem), SetsRun oracle p off scs σ σ' →
      off + scBytes scs ≤ 2 ^ 31 →
      ScalarsAt σ' (p.toNat + 8 + off) scs ∧ σ'.nextAlloc = σ.nextAlloc ∧
      ∀ x n, rangesDisjoint (p.toNat + 8 + off) (scBytes scs) x n = true → σ'.readBytesAt x n = σ.readBytesAt x n
  | [], _, σ, σ', hr, _ => by
    simp only [SetsRun] at hr; subst hr; exact ⟨trivial, rfl, fun _ _ _ => rfl⟩
  | (s, bv) :: rest, off, σ, σ', ⟨sym, w, σ1, hsh, ho, hr⟩, hb => by
    have hbs : 0 < s.byteSize := by cases s <;> decide
    simp only [scBytes] at hb
    obtain ⟨σ2, ho2, hrd, hna, hfr⟩ := hS σ p off s sym w _ hsh (by omega)
    rw [ho] at ho2; cases ho2
    obtain ⟨hsc, hna', hfr'⟩ := setsRun_scalarsAt hS p rest _ σ1 σ' hr (by omega)
    refine ⟨⟨?_, by rw [show p.toNat + 8 + off + s.byteSize = p.toNat + 8 + (off + s.byteSize) by omega]; exact hsc⟩,
      by rw [hna', hna], fun x n hd => ?_⟩
    · rw [hfr' _ _ (by unfold rangesDisjoint; simp only [decide_eq_true_eq]; omega), hrd, setBytes_clamp_w hsh]
    · simp only [scBytes] at hd
      rw [hfr' x n (by unfold rangesDisjoint at hd ⊢; simp only [decide_eq_true_eq] at hd ⊢; omega),
        hfr x n (by unfold rangesDisjoint at hd ⊢; simp only [decide_eq_true_eq] at hd ⊢; omega)]

/-- The scalar-set instructions `emitCtorInitSeq` emits for `items = [(operand, type, source value)]`,
starting at byte offset `off` (the source value is ghost data for the statement). -/
def ssetInstrs (dop : Operand) (cc : CallingConv) : Nat → List (Operand × ScalarTy × BitVec 64) → List LLVMInstr
  | _, [] => []
  | off, (op, s, _) :: rest =>
    match ctorSetScalarShim? s with
    | some (sym, w) => ssetCall sym w dop off op cc :: ssetInstrs dop cc (off + s.byteSize) rest
    | none => []

/-- **Scalar loop at the instruction level.** Assume `ShimSSet oracle`, a destination operand evaluating
to `.ptr p`, and each value operand evaluating to its lowered scalar (`ValLL` form), in any state with
the same registers and globals. Then the emitted scalar sets execute to `{ st with mem := σ' }`, where
`SetsRun oracle p off scs st.mem σ'`, so `setsRun_scalarsAt` applies. -/
theorem ssetInstrs_sim {oracle : Oracle} (hS : ShimSSet oracle) (mod_ : LLVMModule) (k : Nat) (dop : Operand)
    (cc : CallingConv) (p : BitVec 64)
    (hnf : ∀ s sym w, ctorSetScalarShim? s = some (sym, w) → mod_.fns.find? (fun f => f.name == sym) = none) :
    ∀ (items : List (Operand × ScalarTy × BitVec 64)) (off : Nat) (st : ExecState),
      (∀ s' : ExecState, s'.regs = st.regs → s'.globals = st.globals → evalTypedOperand s' (.ptr 0) dop = .ptr p) →
      (∀ op s bv, (op, s, bv) ∈ items → ∃ sym w, ctorSetScalarShim? s = some (sym, w) ∧
        ∀ s' : ExecState, s'.regs = st.regs → s'.globals = st.globals →
          evalTypedOperand s' (.int w) op = .bits w (BitVec.ofNat w.bits bv.toNat)) →
      off + scBytes (items.map (·.2)) ≤ 2 ^ 31 →
      ∃ σ', execInstrsBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
          (ssetInstrs dop cc off items) = .inr { st with mem := σ' } ∧
        SetsRun oracle p off (items.map (·.2)) st.mem σ'
  | [], _, st, _, _, _ => ⟨st.mem, rfl, rfl⟩
  | (op, s, bv) :: rest, off, st, hd, hv, hb => by
    obtain ⟨sym, w, hsh, hev⟩ := hv op s bv (List.mem_cons_self ..)
    have hbs : 0 < s.byteSize := by cases s <;> decide
    simp only [List.map_cons, scBytes] at hb
    obtain ⟨-, -, hsym, hint⟩ := set_info hsh
    obtain ⟨σ1, horc, -, -, -⟩ := hS st.mem p off s sym w (BitVec.ofNat w.bits bv.toNat) hsh (by omega)
    have hc : evalTypedOperand st (.int .i32) (.constInt .i32 (BitVec.ofNat 32 off)) =
        .bits .i32 (BitVec.ofNat 32 off) := rfl
    have hstep : stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
        (ssetCall sym w dop off op cc) = .inr { st with mem := σ1 } := by
      simp only [stepInstrBy, List.map, hd st rfl rfl, hev st rfl rfl, hc]
      simp only [BitVec.ofNat_toNat] at horc
      simp [runCallWith, hsym, hint, hnf s sym w hsh, horc]
    obtain ⟨σ', hx, hr⟩ := ssetInstrs_sim hS mod_ k dop cc p hnf rest (off + s.byteSize) { st with mem := σ1 }
      (fun s' hr hg => hd s' hr hg)
      (fun op' s'' bv' hm => by
        obtain ⟨sym', w', hsh', hev'⟩ := hv op' s'' bv' (List.mem_cons_of_mem _ hm)
        exact ⟨sym', w', hsh', fun s' hr hg => hev' s' hr hg⟩)
      (by simpa using (show off + s.byteSize + scBytes (rest.map (·.2)) ≤ 2 ^ 31 by omega))
    refine ⟨σ', ?_, ⟨sym, w, σ1, hsh, horc, hr⟩⟩
    simp only [ssetInstrs, hsh, execInstrsBy, hstep]
    exact hx

/-- **Frame away from the live regions.** Writes confined to a range `[r, r + m)` that is disjoint from
every live `objSizeS` region, with `nextAlloc` not decreasing, keep `HeapMemS`. -/
theorem heapMemS_frame_away {φ : AddrMap} {h : Heap} {σ σ' : ByteMem} {r m : Nat} (HS : HeapMemS φ h σ)
    (hna : σ.nextAlloc ≤ σ'.nextAlloc)
    (hR : ∀ b o, h.lookup? b = some o → rangesDisjoint (φ b) (objSizeS o) r m = true)
    (hfr : ∀ x n, rangesDisjoint r m x n = true → σ'.readBytesAt x n = σ.readBytesAt x n) :
    HeapMemS φ h σ' := by
  obtain ⟨⟨H1, H2, H3, H4⟩, HS2, HS3⟩ := HS
  have hin : ∀ b o x n, h.lookup? b = some o → φ b ≤ x → x + n ≤ φ b + objSizeS o →
      σ'.readBytesAt x n = σ.readBytesAt x n := fun b o x n hb hx hn =>
    hfr x n (disj_comm (disj_sub (hR b o hb) hx hn (Nat.le_refl _) (Nat.le_refl _)))
  refine ⟨⟨H1, H2, fun b o hb => ?_, fun b o hb => Nat.le_trans (H4 b o hb) hna⟩, fun b o hb => ?_, HS3⟩
  · obtain ⟨w, hrd8, hrc', hoth', htag', hptr'⟩ := H3 b o hb
    have hsz0 : φ b + objSize o ≤ φ b + objSizeS o := by unfold objSizeS; omega
    refine ⟨w, by rw [hin b o _ _ hb (Nat.le_refl _) (by simp only [objSize] at hsz0 ⊢; omega)]; exact hrd8,
      hrc', hoth', htag', fun i v hv => ?_⟩
    obtain ⟨q, hq, hrd⟩ := hptr' i v hv
    have hi : i < o.objs.length := (List.getElem?_eq_some_iff.1 hv).1
    exact ⟨q, hq, by rw [hin b o _ _ hb (by omega) (by simp only [objSize] at hsz0 ⊢; omega)]; exact hrd⟩
  · obtain ⟨hlt, hle, hsc⟩ := HS2 b o hb
    refine ⟨hlt, Nat.le_trans hle hna, scalarsAt_transfer _ _ hsc (fun x n hx hn => hin b o x n hb (by omega) ?_)⟩
    unfold objSizeS objSize; omega

/-- **Alloc with scalar fields (oracle level).** Take the `alloc_ctor(tag, 0, scBytes scs)` call followed by
the scalar initialiser run. Under `ShimAllocS` and `ShimSSet`, this relates `heapAlloc h tag [] scs` under
an extension `φ'` of `φ`, and re-establishes `HeapMemS` and `PtrsBelow`. -/
theorem allocScalars_sim {oracle : Oracle} (hA : ShimAllocS oracle) (hS : ShimSSet oracle)
    {φ : AddrMap} {h h' : Heap} {σ σ1 σ2 : ByteMem} {tag : Nat} {scs : List (ScalarTy × BitVec 64)} {v : Val}
    {lv : LLVMVal} (t : BitVec 32) (HS : HeapMemS φ h σ) (hP : PtrsBelow h)
    (htag : tag < 2 ^ 8) (ht : tag = t.toNat)
    (hroom : σ.nextAlloc + 16 + scBytes scs < 2 ^ 63) (hsz : scBytes scs < 2 ^ 31)
    (ho : oracle "lean_native_rt_alloc_ctor" [.bits .i32 t, .bits .i32 0#32, .bits .i32 (BitVec.ofNat 32 (scBytes scs))] σ =
      some { dst := some lv, mem := σ1 })
    (hrun : ∀ p, lv = .ptr p → SetsRun oracle p 0 scs σ1 σ2)
    (hal : heapAlloc h tag [] scs = some (v, h')) :
    ∃ φ', HeapMemS φ' h' σ2 ∧ PtrsBelow h' ∧ ValRel φ' v lv ∧ (∀ b, b < h.nextAddr → φ' b = φ b) := by
  have hst : (BitVec.ofNat 32 (scBytes scs)).toNat = scBytes scs := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hA' := hA φ h σ t 0#32 (BitVec.ofNat 32 (scBytes scs)) HS (by omega) (by rw [BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hst]; exact hroom)
  obtain ⟨σ', a, ho', HS', h8, hpos, hlt, hna, hdisj, hrc⟩ := hA'
  rw [ho] at ho'
  have hmem : σ1 = σ' := by
    have h := congrArg (fun o : Option ExtResult => o.map ExtResult.mem) ho'
    simpa using h
  have hdst : some lv = some (.ptr (BitVec.ofNat 64 a)) := by
    have h := congrArg (fun o : Option ExtResult => o.map ExtResult.dst) ho'
    simpa using h
  have hlv : lv = .ptr (BitVec.ofNat 64 a) := Option.some.inj hdst
  subst hmem hlv
  simp only [BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hst] at hlt hna hdisj hrc
  rw [← ht] at hrc
  have hpa : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨hsc, hna2, hfr⟩ := setsRun_scalarsAt hS _ scs 0 σ1 σ2 (hrun _ rfl) (by omega)
  rw [hpa, Nat.add_zero] at hsc hfr
  have HS2 : HeapMemS φ h σ2 := heapMemS_frame_away HS' (by omega)
    (fun b o hb => disj_sub (hdisj b o hb) (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)) hfr
  obtain ⟨rfl, H'', hP', -, hag⟩ := heapMemS_alloc_nil HS2 hP h8 hpos (by omega) (by omega) hdisj htag
    (by rw [hfr _ _ (by unfold rangesDisjoint; simp)]; exact hrc) hsc hal
  refine ⟨extendφ φ h.nextAddr a, H'', hP', ⟨_, ?_, rfl⟩, hag⟩
  show BitVec.ofNat 64 a = BitVec.ofNat 64 (if h.nextAddr = h.nextAddr then a else φ h.nextAddr)
  simp

end LeanNative.Proofs.Lowering.ObjRel
