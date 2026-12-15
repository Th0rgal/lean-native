import LeanNative.Semantics.RV32ArenaSource

set_option autoImplicit false

namespace LeanNative.RV32ArenaGuard

open RV32Leaf RV32Memory RV32CopyRange RV32Buffers

variable {pc base : UInt32} {bytes : List UInt8} {bits : Fin 32} {store : Bool} {fetch : Fetch}
  {regs : Reg → UInt32} {data : Bytes} {readable writable : Writable} {arena : ByteArray}

private def opposite (policy : Writable) : Writable := fun address => !(policy address)

private theorem word_conflict {policy : Writable} {address : UInt32}
    (first : wordAllowed policy address = true) (second : wordAllowed (opposite policy) address = true) :
    False := by
  simp only [wordAllowed, Bool.and_eq_true] at first second
  have denied := second.1.1.1.2
  simp [opposite, first.1.1.1.2] at denied

private theorem permitted {test : Bool} {next : Unit → Option Machine} {result : Machine}
    (ran : (guard (test = true) : Option Unit).bind next = some result) : test = true := by
  cases test <;> simp [guard, failure] at ran ⊢

private theorem common_step {state left right : Machine}
    (first : RV32Permissions.step fetch readable writable state = some left)
    (second : RV32Permissions.step fetch (opposite readable) (opposite writable) state = some right)
    (missing : RV32Leaf.step fetch state.cpu = none) : False := by
  simp only [RV32Permissions.step, missing] at first second
  split at first
  · rename_i op decoded
    simp only [decoded] at second
    cases access : writable (op.address state.cpu) <;>
      simp [opposite, access, guard, failure] at first second
  split at first
  · rename_i op decoded
    simp only [decoded] at second
    cases saving : op.saving <;> simp only [saving, Bool.false_eq_true, ite_true, ite_false] at first second <;>
      exact word_conflict (permitted first) (permitted second)
  split at first
  · rename_i op decoded
    simp only [decoded] at second
    cases access : readable (op.address state.cpu) <;>
      simp [opposite, access, guard, failure] at first second
  cases decoded : wordAt fetch state.cpu.pc with
  | none => simp [decoded] at first
  | some op =>
    cases saving : op.saving <;> simp [decoded, saving] at first second <;>
      exact word_conflict (permitted first) (permitted second)

private theorem common_run {state left right : Machine} {steps : Nat}
    (first : RV32Permissions.run fetch readable writable steps state = some left)
    (second : RV32Permissions.run fetch (opposite readable) (opposite writable) steps state = some right) :
    ∃ final, RV32Leaf.run fetch steps state.cpu = some final := by
  induction steps generalizing state with
  | zero => exact ⟨_, rfl⟩
  | succ steps ih =>
    rw [RV32Permissions.run] at first second
    cases scalar : RV32Leaf.step fetch state.cpu with
    | none =>
      obtain ⟨_, one, _⟩ := Option.bind_eq_some_iff.mp first
      obtain ⟨_, two, _⟩ := Option.bind_eq_some_iff.mp second
      exact False.elim (common_step one two scalar)
    | some next =>
      simp only [RV32Permissions.step, scalar, pure, Option.bind_some] at first second
      rw [RV32Leaf.run, scalar, Option.bind_some]
      exact ih first second

theorem Placed.denied (placed : Placed pc bytes base bits store) (loaded : Loaded fetch pc bytes)
    (good : Valid base bits regs) (off : (if store then writable else readable) (base + regs 11) = false) :
    RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ = none := by
  cases ran : RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ with
  | none => rfl
  | some final =>
    have other := placed.accepted loaded regs data (opposite readable) (opposite writable) good
      (by cases store <;> simp [opposite] at off ⊢ <;> exact off)
    obtain ⟨cpu, scalar⟩ := common_run ran other
    have agree (value : UInt8) := placed.accepted loaded regs (fun _ => value)
      (fun _ => true) (fun _ => true) good (by cases store <;> rfl)
    have compare (value : UInt8) := (lift_run scalar (fun _ => true) (fun _ => value)).symm.trans
      ((RV32Permissions.run_same fetch (fun _ => true) 11 ⟨⟨pc, regs⟩, fun _ => value⟩).symm.trans (agree value))
    cases store with
    | false =>
      have same (value : UInt8) : cpu.regs 10 = value.toUInt32 :=
        congrArg (fun state : Machine => state.cpu.regs 10) (Option.some.inj (compare value))
      exact False.elim ((by decide : (0 : UInt32) ≠ 1) ((same 0).symm.trans (same 1)))
    | true =>
      have same (value : UInt8) : value = (regs 13).toUInt8 := by
        have eq := congrArg (fun state : Machine => state.data (base + regs 11)) (Option.some.inj (compare value))
        simpa [put] using eq
      exact False.elim ((by decide : (0 : UInt8) ≠ 1) ((same 0).trans (same 1).symm))

theorem Placed.failure (placed : Placed pc bytes base bits store) (loaded : Loaded fetch pc bytes)
    (good : Valid base bits regs) :
    RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ = none ↔
      (if store then writable else readable) (base + regs 11) = false := by
  refine ⟨fun failed => ?_, placed.denied loaded good⟩
  cases access : (if store then writable else readable) (base + regs 11) with
  | false => rfl
  | true => rw [placed.accepted loaded regs data readable writable good access] at failed; contradiction

theorem Placed.source_rejected (placed : Placed pc bytes base bits store) (loaded : Loaded fetch pc bytes)
    (initial : Represents data base arena) (extent : arena.size = 2^bits.val)
    (bad : regs 10 ≠ base ∨ arena.size ≤ index64 regs ∨ regs 12 ≠ 0) :
    RV32Permissions.run fetch readable writable (fuel regs base) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 44, after regs base bits store⟩, data⟩ ∧ Represents data base arena := by
  refine ⟨placed.rejected loaded regs data readable writable ?_, initial⟩
  rintro ⟨ptr, inside⟩
  rw [← extent] at inside
  rcases bad with wrong | outside | high
  · exact wrong ptr
  · exact Nat.not_lt_of_le outside inside
  · have fits := initial.fits
    unfold index64 at inside
    exact high (UInt32.toNat_inj.mp (show (regs 12).toNat = 0 by omega))

theorem Placed.index_rejected (placed : Placed pc bytes base bits store) (loaded : Loaded fetch pc bytes)
    (initial : Represents data base arena) (extent : arena.size = 2^bits.val)
    (index : USize) (encoded : index64 regs = index.toNat)
    (bad : regs 10 ≠ base ∨ arena.size ≤ index.toNat) :
    RV32Permissions.run fetch readable writable (fuel regs base) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 44, after regs base bits store⟩, data⟩ ∧ Represents data base arena := by
  rw [← encoded] at bad
  exact placed.source_rejected loaded initial extent (bad.imp_right Or.inl)

private theorem source_valid (initial : Represents data base arena) (extent : arena.size = 2^bits.val)
    {index : USize} (inside : index.toNat < arena.size)
    (encoded : index64 regs = index.toNat) :
    index64 regs < 2^bits.val ∧ base + regs 11 = addr base index.toNat := by
  refine ⟨by rw [encoded, ← extent]; exact inside, ?_⟩
  have fits := initial.fits
  unfold index64 at encoded
  rw [addr, show index.toNat = (regs 11).toNat by omega, UInt32.ofNat_toNat]

theorem Placed.uget_outcome (placed : Placed pc bytes base bits false) (loaded : Loaded fetch pc bytes)
    (initial : Represents data base arena) (extent : arena.size = 2^bits.val)
    (index : USize) (inside : index.toNat < arena.size) (ptr : regs 10 = base)
    (encoded : index64 regs = index.toNat) :
    RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ =
      if readable (addr base index.toNat) then
        some ⟨⟨regs 1 &&& 0xfffffffe, fun reg => if reg = 10 then (arena.uget index inside).toUInt32
          else if reg = 13 then base else regs reg⟩, data⟩
      else none := by
  obtain ⟨inRange, pos⟩ := source_valid initial extent inside encoded
  have good : Valid base bits regs := ⟨ptr, inRange⟩
  rw [← pos]
  cases access : readable (base + regs 11) with
  | false => exact placed.denied loaded good access
  | true =>
    have byte := initial.byte index.toNat inside
    rw [Array.getElem?_eq_getElem (show index.toNat < arena.data.size from inside), ← pos] at byte
    rw [placed.accepted loaded regs data readable writable good access]
    unfold returned
    simp only [scratch, Bool.false_eq_true, ite_false, ite_true, false_and, ← Option.some.inj byte]
    rfl

theorem Placed.uset_outcome (placed : Placed pc bytes base bits true) (loaded : Loaded fetch pc bytes)
    (initial : Represents data base arena) (extent : arena.size = 2^bits.val)
    (index : USize) (inside : index.toNat < arena.size) (ptr : regs 10 = base)
    (encoded : index64 regs = index.toNat) :
    let updated := put data (addr base index.toNat) (regs 13).toUInt8
    RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ =
      (if writable (addr base index.toNat) then
        some ⟨⟨regs 1 &&& 0xfffffffe, fun reg => if reg = 10 then base else if reg = 14 then base
          else if reg = 11 then addr base index.toNat else regs reg⟩, updated⟩
      else none) ∧
    Represents updated base (arena.uset index (regs 13).toUInt8 inside) ∧
    ∀ address, address ≠ addr base index.toNat → updated address = data address := by
  obtain ⟨inRange, pos⟩ := source_valid initial extent inside encoded
  have good : Valid base bits regs := ⟨ptr, inRange⟩
  refine ⟨?_, put_set initial index.toNat (regs 13).toUInt8 inside⟩
  rw [← pos]
  cases access : writable (base + regs 11) with
  | false => exact placed.denied loaded good access
  | true =>
    rw [placed.accepted loaded regs data readable writable good access]
    unfold returned
    simp only [scratch, ite_true, true_and]

end LeanNative.RV32ArenaGuard
