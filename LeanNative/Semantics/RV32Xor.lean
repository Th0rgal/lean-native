import LeanNative.Semantics.RV32Transform

set_option autoImplicit false

namespace LeanNative.RV32Xor

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32Buffers

def Xors (last : Nat) (fn : Kernel last) : Prop :=
  ∀ dst src hd hs, (fn dst src hd hs).size = dst.size ∧
    ∀ index : Nat, (fn dst src hd hs).data[index]? = if index ≤ last then
      some (dst.data[index]?.getD 0 ^^^ src.data[index]?.getD 0) else dst.data[index]?

def plan (count index : Nat) := [index, count + index]

def read (dst src : ByteArray) (count index : Nat) : UInt32 :=
  if index < count then RV32Checksum.byte dst index else RV32Checksum.byte src (index - count)

def checkImage (pc : UInt32) (bytes : List UInt8) (last : Nat) : Bool :=
  decide (pc.toNat % 4 = 0 ∧ bytes.length = (last + 1) * 16 + 4 ∧ pc.toNat + bytes.length ≤ 2^32) &&
    widthCheck false bytes && RV32Transform.scan (image pc bytes) (last + 1) (plan (last + 1))
      ((last + 1) * 4) pc (fun _ => none) 0

def Access (start : Machine) (readable writable : Writable) (last : Nat) : Prop :=
  ∀ index ≤ last, readable (addr (start.cpu.read 11) index) = true ∧
    readable (addr (start.cpu.read 10) index) = true ∧ writable (addr (start.cpu.read 10) index) = true

structure Placed (pc : UInt32) (bytes : List UInt8) (last : Nat) (fn : Kernel last) : Prop where
  xors : Xors last fn
  entry : pc.toNat % 4 = 0
  extent : bytes.length = (last + 1) * 16 + 4
  fits : pc.toNat + bytes.length ≤ 2^32
  widths : widthCheck false bytes = true
  witness : Loaded (image pc bytes) pc bytes
  execution : ∀ fetch, Loaded fetch pc bytes → ∀ start : Machine, start.cpu.pc = pc →
    aligned false (start.cpu.read 1) → ∀ readable writable dst src hd hs,
    Represents start.data (start.cpu.read 10) dst → Represents start.data (start.cpu.read 11) src →
    Separate dst src (start.cpu.read 10) (start.cpu.read 11) → Access start readable writable last →
    ∃ final, RV32Permissions.run fetch readable writable ((last + 1) * 4 + 1) start = some final ∧
      final.cpu.pc = start.cpu.read 1 ∧ final.cpu.read 10 = start.cpu.read 10 ∧
      (∀ reg, temporary reg = false → final.cpu.read reg = start.cpu.read reg) ∧
      Represents final.data (final.cpu.read 10) (fn dst src hd hs) ∧
      Represents final.data (start.cpu.read 11) src ∧
      (∀ address : UInt32, address.toNat < (start.cpu.read 10).toNat ∨
        (start.cpu.read 10).toNat + (last + 1) ≤ address.toNat → final.data address = start.data address) ∧
      (CodeBacked fetch writable start.data → CodeBacked fetch writable final.data)

theorem source_correct {last : Nat} {fn : Kernel last} {pc : UInt32} {bytes : List UInt8}
    (spec : Xors last fn) (valid : checkImage pc bytes last = true) : Placed pc bytes last fn := by
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨entry, extent, fits⟩, widths⟩, checked⟩ := valid
  refine ⟨spec, entry, extent, fits, widths, image_loaded fits, ?_⟩
  intro fetch mapped start pos link readable writable dst src hd hs target source apart access
  subst pc
  have fitsDst := target.fits
  have fitsSrc := source.fits
  unfold Separate at apart
  have input : RV32Transform.Inputs start readable writable (read dst src (last + 1)) (last + 1) := by
    constructor
    · constructor <;> omega
    · intro index inside
      refine ⟨(access index (by omega)).1, ?_⟩
      simp [read, Nat.not_lt_of_le (Nat.le_add_right (last + 1) index), RV32Checksum.byte,
        source.byte index (by omega)]
    · intro index inside
      obtain ⟨_, load, store⟩ := access index (by omega)
      exact ⟨load, by simp [read, inside, RV32Checksum.byte, target.byte index (by omega)], store⟩
  obtain ⟨final, ran, ret, pointer, saved, memory⟩ := RV32Transform.scan_correct mapped input link
    (current := start) ⟨RV32Checksum.Tracks.start _ _, MappedPrefix.empty⟩ (Nat.zero_le _) checked
  refine ⟨final, ran, ret, pointer, saved, ?_, ⟨fitsSrc, ?_⟩, memory.frame,
    fun backed => RV32Permissions.code_preserved backed ran⟩
  · obtain ⟨size, values⟩ := spec dst src hd hs
    rw [pointer]
    refine ⟨by rw [size]; exact fitsDst, ?_⟩
    intro index inside
    rw [size] at inside
    rw [values]
    split
    · rename_i low
      have ok := Nat.lt_succ_of_le low
      rw [memory.copied index ok]
      simp [RV32Transform.value, plan, RV32Checksum.evalOffsets, read, ok, RV32Checksum.byte,
        Nat.not_lt_of_le (Nat.le_add_right (last + 1) index)]
    · rw [memory.frame _ (by rw [addr_nat fitsDst inside]; omega)]
      exact target.byte index inside
  · intro index inside
    rw [memory.frame _ (by rw [addr_nat fitsSrc inside]; omega)]
    exact source.byte index inside

theorem Placed.firstExit {last : Nat} {fn : Kernel last} {pc : UInt32} {bytes : List UInt8}
    (placed : Placed pc bytes last fn) {fetch : Fetch} (mapped : Loaded fetch pc bytes)
    {start : Machine} (pos : start.cpu.pc = pc) (link : aligned false (start.cpu.read 1))
    (external : image pc bytes (start.cpu.read 1) = none) {readable writable : Writable}
    {dst src : ByteArray} (hd : last < dst.size) (hs : last < src.size)
    (target : Represents start.data (start.cpu.read 10) dst) (source : Represents start.data (start.cpu.read 11) src)
    (apart : Separate dst src (start.cpu.read 10) (start.cpu.read 11)) (access : Access start readable writable last) :
    ∃ final, RV32Permissions.FirstExit fetch pc bytes readable writable ((last + 1) * 4 + 1) start final ∧
      final.cpu.read 10 = start.cpu.read 10 ∧
      (∀ reg, temporary reg = false → final.cpu.read reg = start.cpu.read reg) ∧
      Represents final.data (final.cpu.read 10) (fn dst src hd hs) ∧
      Represents final.data (start.cpu.read 11) src ∧
      (∀ address : UInt32, address.toNat < (start.cpu.read 10).toNat ∨
        (start.cpu.read 10).toNat + (last + 1) ≤ address.toNat → final.data address = start.data address) ∧
      (CodeBacked fetch writable start.data → CodeBacked fetch writable final.data) := by
  obtain ⟨final, ran, ret, pointer, saved, output, preserved, frame, _⟩ := placed.execution _ placed.witness
    start pos link readable writable dst src hd hs target source apart access
  have exit := RV32Permissions.firstExit mapped ran ret external
  exact ⟨final, exit, pointer, saved, output, preserved, frame, fun backed =>
    RV32Permissions.code_preserved backed exit.1⟩

end LeanNative.RV32Xor
