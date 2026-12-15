import LeanNative.Semantics.RV32Permissions
import LeanNative.Semantics.RV32Counted

set_option autoImplicit false

namespace LeanNative.RV32CopyRange

open RV32Leaf RV32Memory

structure Bounds (src dst : UInt32) (len : Nat) : Prop where
  srcEnd : src.toNat + len ≤ 2 ^ 32
  dstEnd : dst.toNat + len ≤ 2 ^ 32
  disjoint : src.toNat + len ≤ dst.toNat ∨ dst.toNat + len ≤ src.toNat

def addr (base : UInt32) (offset : Nat) : UInt32 := base + UInt32.ofNat offset

theorem addr_nat {base : UInt32} {offset len : Nat}
    (bound : base.toNat + len ≤ 2 ^ 32) (inside : offset < len) :
    (addr base offset).toNat = base.toNat + offset := by
  rw [addr, UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show offset < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (by omega)]

structure MappedPrefix (initial current : Bytes) (dst : UInt32) (count : Nat)
    (expected : Nat → UInt8) : Prop where
  copied : ∀ index : Nat, index < count → current (addr dst index) = expected index
  frame : ∀ index : UInt32, index.toNat < dst.toNat ∨ dst.toNat + count ≤ index.toNat →
    current index = initial index

abbrev Prefix (initial current : Bytes) (src dst : UInt32) (count : Nat) :=
  MappedPrefix initial current dst count (fun index => initial (addr src index))

variable {initial current : Bytes} {src dst : UInt32} {count len : Nat} {expected : Nat → UInt8}

theorem MappedPrefix.empty : MappedPrefix initial initial dst 0 expected :=
  ⟨fun _ impossible => by omega, fun _ _ => rfl⟩

theorem zero : Prefix initial initial src dst 0 := MappedPrefix.empty

theorem Prefix.source (inv : Prefix initial current src dst count)
    (bounds : Bounds src dst len) (more : count < len) :
    current (addr src count) = initial (addr src count) := by
  apply inv.frame
  rw [addr_nat bounds.srcEnd more]
  have separate := bounds.disjoint
  omega

theorem MappedPrefix.extend (inv : MappedPrefix initial current dst count expected)
    (bound : dst.toNat + len ≤ 2 ^ 32) (more : count < len) :
    MappedPrefix initial (put current (addr dst count) (expected count)) dst (count + 1) expected := by
  have target := addr_nat bound more
  constructor
  · intro index inside
    by_cases last : index = count
    · subst index
      simp [put]
    · have earlier : index < count := by omega
      have distinct : addr dst index ≠ addr dst count := by
        intro same
        have position := addr_nat bound (Nat.lt_trans earlier more)
        rw [same] at position
        omega
      simpa [put, distinct] using inv.copied index earlier
  · intro index outside
    have distinct : index ≠ addr dst count := by
      intro same
      rw [same] at outside
      omega
    rw [put, ite_eq_right distinct]
    exact inv.frame index (by omega)

theorem Prefix.next (inv : Prefix initial current src dst count)
    (bounds : Bounds src dst len) (more : count < len) :
    Prefix initial (put current (addr dst count) (current (addr src count))) src dst (count + 1) := by
  rw [inv.source bounds more]
  exact inv.extend bounds.dstEnd more

def cursor (pc : UInt32) : Nat → UInt32
  | 0 => pc
  | index + 1 => cursor pc index + 8

def scratchAt (fetch : Fetch) (pc : UInt32) : Reg :=
  ((loadAt fetch pc).map Load.dst).getD 0

def check (fetch : Fetch) (pc : UInt32) (source target : Reg) (scratch : Reg → Bool) (len : Nat) : Nat → Bool
  | 0 => true
  | index + 1 =>
    let tmp := scratchAt fetch (cursor pc index)
    check fetch pc source target scratch len index &&
    decide (scratch tmp = true ∧ (tmp ≠ source ∨ index + 1 = len) ∧ tmp ≠ target) &&
    RV32ByteCopy.check fetch (cursor pc index) ⟨source, tmp, UInt32.ofNat index⟩
      ⟨target, tmp, UInt32.ofNat index⟩

theorem run_prefix {fetch : Fetch} {start : Machine} {source target : Reg} {readable writable : Writable}
    {scratch : Reg → Bool} (code : check fetch start.cpu.pc source target scratch len count = true)
    (bounds : Bounds (start.cpu.read source) (start.cpu.read target) len) (within : count ≤ len)
    (access : ∀ index, index < len → readable (addr (start.cpu.read source) index) = true ∧
      writable (addr (start.cpu.read target) index) = true) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable (count * 2) start = some final ∧
      final.cpu.pc = cursor start.cpu.pc count ∧
      (∀ reg, scratch reg = false ∨ reg = target ∨ (reg = source ∧ count < len) →
        final.cpu.read reg = start.cpu.read reg) ∧
      Prefix start.data final.data (start.cpu.read source) (start.cpu.read target) count := by
  induction count with
  | zero => exact ⟨start, rfl, rfl, fun _ _ => rfl, zero⟩
  | succ index ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at code
    obtain ⟨⟨earlier, canWrite, fromSrc, toDst⟩, pair⟩ := code
    obtain ⟨mid, ran, pos, frame, inv⟩ := ih earlier (by omega)
    generalize scratchAt fetch (cursor start.cpu.pc index) = tmp at canWrite fromSrc toDst pair
    rw [← pos] at pair
    have nz : tmp ≠ 0 := (of_decide_eq_true pair).1
    have step := RV32Permissions.validate (start := mid) pair
      (by unfold Load.address addr; rw [frame source (.inr (.inr ⟨rfl, within⟩))])
      (by rw [RV32ByteCopy.destination_eq _ _ _ nz, ite_eq_right (Ne.symm toDst)];
          unfold Store.address addr; rw [frame target (.inr (.inl rfl))])
      (access index within).1 (access index within).2
    rw [Nat.succ_mul, RV32Permissions.run_append ran]
    refine ⟨_, step, ?_, ?_, inv.next bounds within⟩
    · exact congrArg (· + 8) pos
    · intro reg keep
      have other : reg ≠ tmp := by
        intro same
        subst reg
        rcases keep with saved | targetEq | ⟨sourceEq, more⟩
        · simp [saved] at canWrite
        · exact toDst targetEq
        · exact Nat.ne_of_lt more (fromSrc.resolve_left (fun ne => ne sourceEq))
      refine (RV32ByteCopy.reg_frame _ _ _ _ reg other).trans (frame reg ?_)
      exact keep.imp_right (fun rest => rest.imp_right (fun eq => ⟨eq.1, within⟩))

def checkCopy (fetch : Fetch) (pc : UInt32) (length : Nat) : Bool :=
  let exit := cursor pc length
  check fetch pc 11 10 RV32Scalar.temporary length length &&
    decide (fetchInst fetch exit = some (.jalr 0 1 0) ∨ fetchInst fetch exit = some (.jr 1))

theorem copy_separate {fetch : Fetch} {start : Machine} {readable writable : Writable}
    (code : checkCopy fetch start.cpu.pc len = true)
    (bounds : Bounds (start.cpu.read 11) (start.cpu.read 10) len)
    (access : ∀ index, index < len → readable (addr (start.cpu.read 11) index) = true ∧
      writable (addr (start.cpu.read 10) index) = true) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable (len * 2 + 1) start = some final ∧
      final.cpu.pc = start.cpu.read 1 &&& 0xfffffffe ∧
      final.cpu.read 10 = start.cpu.read 10 ∧
      (∀ reg, RV32Scalar.temporary reg = false → final.cpu.read reg = start.cpu.read reg) ∧
      Prefix start.data final.data (start.cpu.read 11) (start.cpu.read 10) len := by
  obtain ⟨body, ret⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨mid, ran, pos, frame, copied⟩ := run_prefix body bounds (Nat.le_refl len) access
  have exit := of_decide_eq_true ret
  rw [← pos] at exit
  rw [RV32Permissions.run_append ran]
  refine ⟨_, RV32Permissions.return_run mid.cpu.regs mid.data exit, ?_,
    frame 10 (.inr (.inl rfl)), fun reg saved => frame reg (.inl saved), copied⟩
  exact congrArg (· &&& 0xfffffffe) (frame 1 (.inl (by decide)))

theorem copy_correct {fetch : Fetch} {start : Machine} {allowed : Writable}
    (code : checkCopy fetch start.cpu.pc len = true)
    (bounds : Bounds (start.cpu.read 11) (start.cpu.read 10) len)
    (access : ∀ index, index < len → allowed (addr (start.cpu.read 11) index) = true ∧
      allowed (addr (start.cpu.read 10) index) = true) :
    ∃ final : Machine, RV32Memory.run fetch allowed (len * 2 + 1) start = some final ∧
      final.cpu.pc = start.cpu.read 1 &&& 0xfffffffe ∧
      final.cpu.read 10 = start.cpu.read 10 ∧
      (∀ reg, RV32Scalar.temporary reg = false → final.cpu.read reg = start.cpu.read reg) ∧
      Prefix start.data final.data (start.cpu.read 11) (start.cpu.read 10) len := by
  simpa only [RV32Permissions.run_same] using copy_separate code bounds access

theorem Prefix.protected_byte {writable : Writable} (inv : Prefix initial current src dst len)
    (bounds : Bounds src dst len) (writes : ∀ index, index < len → writable (addr dst index) = true)
    (address : UInt32) (protectedAt : writable address = false) : current address = initial address := by
  apply inv.frame
  by_cases outside : address.toNat < dst.toNat ∨ dst.toNat + len ≤ address.toNat
  · exact outside
  have inside : address.toNat - dst.toNat < len := by omega
  have same : addr dst (address.toNat - dst.toNat) = address := by
    apply UInt32.toNat_inj.mp
    rw [addr_nat bounds.dstEnd inside]
    omega
  have conflict := writes _ inside
  rw [same, protectedAt] at conflict
  contradiction

def CodeBacked (fetch : Fetch) (writable : Writable) (data : Bytes) : Prop :=
  ∀ address byte, fetch address = some byte → writable address = false ∧ data address = byte

theorem code_preserved {fetch : Fetch} {start : Machine} {readable writable : Writable}
    (code : checkCopy fetch start.cpu.pc len = true)
    (bounds : Bounds (start.cpu.read 11) (start.cpu.read 10) len)
    (access : ∀ index, index < len → readable (addr (start.cpu.read 11) index) = true ∧
      writable (addr (start.cpu.read 10) index) = true)
    (backed : CodeBacked fetch writable start.data) {final : Machine}
    (ran : RV32Permissions.run fetch readable writable (len * 2 + 1) start = some final) :
    CodeBacked fetch writable final.data := by
  obtain ⟨output, done, _, _, _, copied⟩ := copy_separate code bounds access
  rw [ran] at done
  cases done
  intro address byte mapped
  obtain ⟨protectedAt, value⟩ := backed address byte mapped
  exact ⟨protectedAt, (copied.protected_byte bounds (fun index ok => (access index ok).2)
    address protectedAt).trans value⟩

end LeanNative.RV32CopyRange
