import LeanNative.Semantics.RV32CopyLoaded
import LeanNative.Semantics.RV32CopyDenied
import LeanNative.Semantics.RV32PermissionsLocality

set_option autoImplicit false

namespace LeanNative.RV32Buffers

open RV32Leaf RV32Memory RV32CopyRange RV32Scalar

abbrev Kernel (last : Nat) := (dst src : ByteArray) → last < dst.size → last < src.size → ByteArray

def Copies (last : Nat) (fn : Kernel last) : Prop :=
  ∀ dst src hd hs, (fn dst src hd hs).size = dst.size ∧
    ∀ index : Nat, (fn dst src hd hs).data[index]? =
      if index ≤ last then src.data[index]? else dst.data[index]?

structure Represents (data : Bytes) (base : UInt32) (buffer : ByteArray) : Prop where
  fits : base.toNat + buffer.size ≤ 2^32
  byte : ∀ index, index < buffer.size → buffer.data[index]? = some (data (addr base index))

def Separate (dst src : ByteArray) (target source : UInt32) : Prop :=
  target.toNat + dst.size ≤ source.toNat ∨ source.toNat + src.size ≤ target.toNat

def Implements (pc : UInt32) (bytes : List UInt8) (last : Nat) (fn : Kernel last) : Prop :=
  Loaded (image pc bytes) pc bytes ∧
  ∀ (fetch : Fetch) (_mapped : Loaded fetch pc bytes) (start : Machine) (_entry : start.cpu.pc = pc)
    (readable writable : Writable)
    (dst src : ByteArray) (hd : last < dst.size) (hs : last < src.size)
    (_toDst : Represents start.data (start.cpu.read 10) dst)
    (_fromSrc : Represents start.data (start.cpu.read 11) src)
    (_apart : Separate dst src (start.cpu.read 10) (start.cpu.read 11))
    (_access : ∀ index, index ≤ last → readable (addr (start.cpu.read 11) index) = true ∧
      writable (addr (start.cpu.read 10) index) = true),
    ∃ final : Machine, RV32Permissions.run fetch readable writable ((last + 1) * 2 + 1) start = some final ∧
      final.cpu.pc = start.cpu.read 1 &&& 0xfffffffe ∧ final.cpu.read 10 = start.cpu.read 10 ∧
      (∀ reg, temporary reg = false → final.cpu.read reg = start.cpu.read reg) ∧
      (fn dst src hd hs).size = dst.size ∧
      Represents final.data (final.cpu.read 10) (fn dst src hd hs) ∧
      Represents final.data (start.cpu.read 11) src ∧
      Prefix start.data final.data (start.cpu.read 11) (start.cpu.read 10) (last + 1) ∧
      (CodeBacked fetch writable start.data → CodeBacked fetch writable final.data)

def checkImage (pc : UInt32) (bytes : List UInt8) (last : Nat) : Bool :=
  decide (pc.toNat % 4 = 0 ∧ bytes.length = (last + 1) * 8 + 4 ∧ pc.toNat + bytes.length ≤ 2^32) &&
    widthCheck false bytes && checkCopy (image pc bytes) pc (last + 1)

theorem source_correct {last : Nat} {fn : Kernel last} {pc : UInt32} {bytes : List UInt8}
    (spec : Copies last fn) (valid : checkImage pc bytes last = true) : Implements pc bytes last fn := by
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_, _, fits⟩, _⟩, checked⟩ := valid
  refine ⟨image_loaded fits, ?_⟩
  intro fetch mapped start entry readable writable dst src hd hs toDst fromSrc apart access
  subst pc
  have code := checkCopy_loaded mapped checked
  have fitsDst := toDst.fits
  have fitsSrc := fromSrc.fits
  unfold Separate at apart
  have bounds : Bounds (start.cpu.read 11) (start.cpu.read 10) (last + 1) := by
    constructor <;> omega
  obtain ⟨final, ran, link, target, saved, copied⟩ :=
    copy_separate code bounds (fun index ok => access index (Nat.le_of_lt_succ ok))
  refine ⟨final, ran, link, target, saved, (spec dst src hd hs).1, ?_, ⟨fitsSrc, ?_⟩, copied, fun backed =>
    RV32Permissions.code_preserved backed ran⟩
  · obtain ⟨size, values⟩ := spec dst src hd hs
    rw [target]
    refine ⟨by rw [size]; exact fitsDst, ?_⟩
    intro index inside
    rw [size] at inside
    rw [values]
    split
    · rename_i low
      rw [copied.copied index (Nat.lt_succ_of_le low)]
      exact fromSrc.byte index (by omega)
    · rw [copied.frame _ (by rw [addr_nat fitsDst inside]; omega)]
      exact toDst.byte index inside
  · intro index inside
    rw [copied.frame _ (by rw [addr_nat fitsSrc inside]; omega)]
    exact fromSrc.byte index inside

structure Placed (pc : UInt32) (bytes : List UInt8) (last : Nat) (fn : Kernel last) : Prop where
  copies : Copies last fn
  entry : pc.toNat % 4 = 0
  extent : bytes.length = (last + 1) * 8 + 4
  fits : pc.toNat + bytes.length ≤ 2^32
  widths : widthCheck false bytes = true
  implements : Implements pc bytes last fn
  failure : ∀ fetch, Loaded fetch pc bytes → ∀ start : Machine, start.cpu.pc = pc →
    Bounds (start.cpu.read 11) (start.cpu.read 10) (last + 1) → ∀ readable writable,
      RV32Permissions.run fetch readable writable ((last + 1) * 2 + 1) start = none ↔
        ∃ index < last + 1, RV32CopyDenied.Denied start readable writable index

theorem placed_correct {last : Nat} {fn : Kernel last} {pc : UInt32} {bytes : List UInt8}
    (spec : Copies last fn) (valid : checkImage pc bytes last = true) : Placed pc bytes last fn := by
  have execution := source_correct spec valid
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨entry, extent, fits⟩, widths⟩, checked⟩ := valid
  refine ⟨spec, entry, extent, fits, widths, execution, ?_⟩
  intro fetch mapped start initial bounds readable writable
  subst pc
  exact RV32CopyDenied.copy_failure (checkCopy_loaded mapped checked) bounds

theorem Implements.protected_run {pc : UInt32} {bytes : List UInt8} {last : Nat} {fn : Kernel last}
    (verified : Implements pc bytes last fn) {fetch : Fetch} (mapped : Loaded fetch pc bytes)
    (start : Machine) (entry : start.cpu.pc = pc) (link : aligned false (start.cpu.read 1))
    (readable writable : Writable) (backed : CodeBacked fetch writable start.data)
    (dst src : ByteArray) (hd : last < dst.size) (hs : last < src.size)
    (toDst : Represents start.data (start.cpu.read 10) dst)
    (fromSrc : Represents start.data (start.cpu.read 11) src)
    (apart : Separate dst src (start.cpu.read 10) (start.cpu.read 11))
    (access : ∀ index, index ≤ last → readable (addr (start.cpu.read 11) index) = true ∧
      writable (addr (start.cpu.read 10) index) = true) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable ((last + 1) * 2 + 1) start = some final ∧
      final.cpu.pc = start.cpu.read 1 ∧ final.cpu.read 10 = start.cpu.read 10 ∧
      (∀ reg, temporary reg = false → final.cpu.read reg = start.cpu.read reg) ∧
      (fn dst src hd hs).size = dst.size ∧
      Represents final.data (final.cpu.read 10) (fn dst src hd hs) ∧
      Represents final.data (start.cpu.read 11) src ∧
      Prefix start.data final.data (start.cpu.read 11) (start.cpu.read 10) (last + 1) ∧
      CodeBacked fetch writable final.data ∧
      ∀ index, index ≤ last → fetch (addr (start.cpu.read 10) index) = none := by
  obtain ⟨final, ran, ret, target, saved, size, output, source, frame, preserve⟩ :=
    verified.2 fetch mapped start entry readable writable dst src hd hs toDst fromSrc apart access
  refine ⟨final, ran, ret.trans (aligned_mask link), target, saved, size, output, source, frame,
    preserve backed, ?_⟩
  intro index inside
  cases found : fetch (addr (start.cpu.read 10) index) with
  | none => rfl
  | some byte =>
    have denied := (backed _ byte found).1
    rw [(access index inside).2] at denied
    contradiction

end LeanNative.RV32Buffers
