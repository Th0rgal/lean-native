import LeanNative.Semantics.RV32Buffers

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

open RV32Memory RV32CopyRange RV32Buffers

abbrev Kernel := (dst : ByteArray) → (count : UInt32) → (src : ByteArray) →
  count.toNat ≤ dst.size → count.toNat ≤ src.size → ByteArray

def combine (isXor : Bool) (source target : UInt8) : UInt8 :=
  if isXor then source ^^^ target else source

def update (isXor : Bool) (dst src : ByteArray) (index : Nat)
    (hd : index < dst.size) (hs : index < src.size) : ByteArray :=
  dst.set index (combine isXor (src.get index hs) (dst.get index hd)) hd

theorem update_size {isXor dst src index hd hs} :
    (update isXor dst src index hd hs).size = dst.size := by
  simp only [update, ByteArray.size, ByteArray.data_set, Array.size_set]

def Recurrence (fn : Kernel) (isXor : Bool) : Prop :=
  (∀ dst src hd hs, fn dst 0 src hd hs = dst) ∧
  ∀ dst count src hd hs, count ≠ 0 → ∀ (insideD : (count - 1).toNat < dst.size)
    (insideS : (count - 1).toNat < src.size),
    fn dst count src hd hs = fn (update isXor dst src (count - 1).toNat insideD insideS)
      (count - 1) src (by rw [update_size]; exact Nat.le_of_lt insideD) (Nat.le_of_lt insideS)

theorem Recurrence.result {fn : Kernel} {isXor : Bool} (spec : Recurrence fn isXor)
    (dst : ByteArray) (count : UInt32) (src : ByteArray) (hd hs) :
    (fn dst count src hd hs).size = dst.size ∧
    ∀ index : Nat, (fn dst count src hd hs).data[index]? =
      if index < count.toNat then
        (src.data[index]?).bind fun input => (dst.data[index]?).map (combine isXor input)
      else dst.data[index]? := by
  generalize size : count.toNat = length
  induction length generalizing count dst with
  | zero =>
    have zero : count = 0 := UInt32.toNat_inj.mp size
    subst count
    simp [spec.1]
  | succ length ih =>
    have nonzero : count ≠ 0 := fun eq => Nat.noConfusion (show 0 = length + 1 by rw [← size, eq]; rfl)
    have positive : 1 ≤ count := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ count.toNat; omega)
    have prev : (count - 1).toNat = length := by rw [UInt32.toNat_sub_of_le _ _ positive, size]; rfl
    have insideD : (count - 1).toNat < dst.size := by omega
    have insideS : (count - 1).toNat < src.size := by omega
    rw [spec.2 _ _ _ _ _ nonzero insideD insideS]
    obtain ⟨same, bytes⟩ := ih (update isXor dst src _ insideD insideS) (count - 1)
      (by rw [update_size]; exact Nat.le_of_lt insideD) (Nat.le_of_lt insideS) prev
    refine ⟨same.trans update_size, fun index => ?_⟩
    rw [bytes, update, ByteArray.data_set, Array.getElem?_set]
    by_cases atHead : index = (count - 1).toNat
    · subst index
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega),
        Array.getElem?_eq_getElem (show (count - 1).toNat < src.data.size from insideS),
        Array.getElem?_eq_getElem (show (count - 1).toNat < dst.data.size from insideD)]
      rfl
    · have below : index < length + 1 ↔ index < length :=
        ⟨fun _ => by omega, Nat.lt_succ_of_lt⟩
      simp only [ite_eq_right (Ne.symm atHead), below]

def storeByte (isXor : Bool) (data : Bytes) (target source : UInt32) (index : Nat) : Bytes :=
  put data (addr target index) (combine isXor (data (addr source index)) (data (addr target index)))

theorem store_correct {data : Bytes} {target source : UInt32} {dst src : ByteArray}
    (toDst : Represents data target dst) (fromSrc : Represents data source src)
    (apart : Separate dst src target source) (isXor : Bool) (index : Nat)
    (hd : index < dst.size) (hs : index < src.size) :
    let result := storeByte isXor data target source index
    Represents result target (update isXor dst src index hd hs) ∧
    Represents result source src ∧
    ∀ address, address ≠ addr target index → result address = data address := by
  have position := addr_nat toDst.fits hd
  have read {array : ByteArray} {base : UInt32} (rep : Represents data base array)
      (inside : index < array.size) : array.get index inside = data (addr base index) := by
    have byte := rep.byte index inside
    rw [Array.getElem?_eq_getElem (show index < array.data.size from inside)] at byte
    exact Option.some.inj byte
  have frame (address : UInt32) (other : address ≠ addr target index) :
      storeByte isXor data target source index address = data address := by
    simp [storeByte, put, other]
  refine ⟨⟨by rw [update_size]; exact toDst.fits, ?_⟩, ⟨fromSrc.fits, ?_⟩, frame⟩
  · intro offset inside
    rw [update_size] at inside
    rw [update, ByteArray.data_set, Array.getElem?_set]
    by_cases same : index = offset
    · subst offset
      simp only [ite_true, read fromSrc hs, read toDst hd, storeByte, put]
    · have different : addr target offset ≠ addr target index := by
        have placed := addr_nat toDst.fits inside
        intro equal
        rw [equal] at placed
        omega
      rw [ite_eq_right same, frame _ different]
      exact toDst.byte offset inside
  · intro offset inside
    have different : addr source offset ≠ addr target index := by
      have placed := addr_nat fromSrc.fits inside
      intro equal
      rw [equal] at placed
      unfold Separate at apart
      omega
    rw [frame _ different]
    exact fromSrc.byte offset inside

def stores (isXor : Bool) (target source : UInt32) : Nat → Bytes → Bytes
  | 0, data => data
  | length + 1, data => stores isXor target source length (storeByte isXor data target source length)

theorem stores_frame (isXor : Bool) (target source address : UInt32) (length : Nat) (data : Bytes)
    (outside : ∀ index < length, address ≠ addr target index) :
    stores isXor target source length data address = data address := by
  induction length generalizing data with
  | zero => rfl
  | succ length ih =>
    rw [stores, ih _ (fun index inside => outside index (by omega))]
    simp [storeByte, put, outside length (Nat.lt_succ_self _)]

theorem stores_correct {fn : Kernel} {isXor : Bool} (spec : Recurrence fn isXor)
    {data : Bytes} {target source : UInt32} {dst src : ByteArray}
    (toDst : Represents data target dst) (fromSrc : Represents data source src)
    (apart : Separate dst src target source) (count : UInt32) (hd hs) :
    let result := stores isXor target source count.toNat data
    Represents result target (fn dst count src hd hs) ∧ Represents result source src := by
  generalize size : count.toNat = length
  induction length generalizing count data dst with
  | zero =>
    have zero : count = 0 := UInt32.toNat_inj.mp size
    subst count
    rw [spec.1]
    exact ⟨toDst, fromSrc⟩
  | succ length ih =>
    have nonzero : count ≠ 0 := fun eq => Nat.noConfusion (show 0 = length + 1 by rw [← size, eq]; rfl)
    have positive : 1 ≤ count := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ count.toNat; omega)
    have prev : (count - 1).toNat = length := by rw [UInt32.toNat_sub_of_le _ _ positive, size]; rfl
    have insideD : (count - 1).toNat < dst.size := by omega
    have insideS : (count - 1).toNat < src.size := by omega
    obtain ⟨written, retained, _⟩ := store_correct toDst fromSrc apart isXor _ insideD insideS
    have separated : Separate (update isXor dst src _ insideD insideS) src target source := by
      simpa only [Separate, update_size] using apart
    have tail := ih written retained separated (count - 1)
      (by rw [update_size]; exact Nat.le_of_lt insideD) (Nat.le_of_lt insideS) prev
    rw [spec.2 _ _ _ _ _ nonzero insideD insideS, stores]
    simpa only [prev] using tail

end LeanNative.RV32WriteLoop
