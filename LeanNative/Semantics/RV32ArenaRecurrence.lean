import LeanNative.Semantics.RV32WriteArena

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

abbrev ArenaKernel := (arena : ByteArray) → (dst src : Nat) → (count : UInt32) →
  dst + count.toNat ≤ arena.size → src + count.toNat ≤ arena.size → ByteArray

def arenaUpdate (isXor : Bool) (arena : ByteArray) (dst src index : Nat)
    (hd : dst + index < arena.size) (hs : src + index < arena.size) : ByteArray :=
  arena.set (dst + index) (combine isXor (arena.get (src + index) hs) (arena.get (dst + index) hd)) hd

theorem arenaUpdate_size {isXor arena dst src index hd hs} :
    (arenaUpdate isXor arena dst src index hd hs).size = arena.size := by
  simp only [arenaUpdate, ByteArray.size, ByteArray.data_set, Array.size_set]

def ArenaRecurrence (run : ArenaKernel) (isXor : Bool) : Prop :=
  (∀ arena dst src hd hs, run arena dst src 0 hd hs = arena) ∧
  ∀ arena dst src count hd hs, count ≠ 0 →
    ∀ (insideD : dst + (count - 1).toNat < arena.size) (insideS : src + (count - 1).toNat < arena.size),
    run arena dst src count hd hs =
      run (arenaUpdate isXor arena dst src (count - 1).toNat insideD insideS) dst src (count - 1)
        (by rw [arenaUpdate_size]; exact Nat.le_of_lt insideD)
        (by rw [arenaUpdate_size]; exact Nat.le_of_lt insideS)

variable {run : ArenaKernel} {isXor : Bool}

theorem ArenaRecurrence.result (spec : ArenaRecurrence run isXor)
    (arena : ByteArray) (dst src : Nat) (count : UInt32) (hd hs)
    (apart : dst + count.toNat ≤ src ∨ src + count.toNat ≤ dst) :
    (run arena dst src count hd hs).size = arena.size ∧
    ∀ index : Nat, (run arena dst src count hd hs).data[index]? =
      if dst ≤ index ∧ index < dst + count.toNat then
        (arena.data[src + (index - dst)]?).bind fun input =>
          (arena.data[index]?).map (combine isXor input)
      else arena.data[index]? := by
  generalize size : count.toNat = length
  induction length generalizing count arena with
  | zero =>
    have zero : count = 0 := UInt32.toNat_inj.mp size
    subst count
    rw [spec.1]
    exact ⟨rfl, fun index => (ite_eq_right (by omega)).symm⟩
  | succ length ih =>
    have positive : 1 ≤ count := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ count.toNat; omega)
    have nonzero : count ≠ 0 := fun eq => Nat.noConfusion (show 0 = length + 1 by rw [← size, eq]; rfl)
    have prev : (count - 1).toNat = length := by rw [UInt32.toNat_sub_of_le _ _ positive, size]; rfl
    have insideD : dst + (count - 1).toNat < arena.size := by omega
    have insideS : src + (count - 1).toNat < arena.size := by omega
    rw [spec.2 _ _ _ _ _ _ nonzero insideD insideS]
    obtain ⟨same, bytes⟩ := ih (arenaUpdate isXor arena dst src _ insideD insideS) (count - 1)
      (by rw [arenaUpdate_size]; exact Nat.le_of_lt insideD)
      (by rw [arenaUpdate_size]; exact Nat.le_of_lt insideS)
      (apart.imp (fun _ => by omega) (fun _ => by omega)) prev
    refine ⟨same.trans arenaUpdate_size, fun index => ?_⟩
    rw [bytes, arenaUpdate, ByteArray.data_set]
    by_cases hit : index = dst + (count - 1).toNat
    · subst index
      rw [ite_eq_right (by omega), Array.getElem?_set, ite_eq_left rfl,
        ite_eq_left ⟨Nat.le_add_right .., by omega⟩, Nat.add_sub_cancel_left,
        Array.getElem?_eq_getElem (show src + (count - 1).toNat < arena.data.size from insideS),
        Array.getElem?_eq_getElem (show dst + (count - 1).toNat < arena.data.size from insideD)]
      rfl
    · by_cases inside : dst ≤ index ∧ index < dst + length
      · have untouched : dst + (count - 1).toNat ≠ src + (index - dst) := by omega
        rw [ite_eq_left inside, ite_eq_left ⟨inside.1, by omega⟩, Array.getElem?_set,
          ite_eq_right untouched, Array.getElem?_set, ite_eq_right (Ne.symm hit)]
      · have below (bound : index < dst + (length + 1)) : index < dst + length := by
          clear inside
          omega
        rw [ite_eq_right inside, ite_eq_right (fun within => inside ⟨within.1, below within.2⟩),
          Array.getElem?_set, ite_eq_right (Ne.symm hit)]

theorem ArenaRecurrence.frame (spec : ArenaRecurrence run isXor)
    (arena : ByteArray) (dst src : Nat) (count : UInt32) (hd hs)
    (apart : dst + count.toNat ≤ src ∨ src + count.toNat ≤ dst)
    (index : Nat) (outside : index < dst ∨ dst + count.toNat ≤ index) :
    (run arena dst src count hd hs).data[index]? = arena.data[index]? := by
  rw [(spec.result arena dst src count hd hs apart).2, ite_eq_right (by omega)]

theorem ArenaRecurrence.eq_arenaResult (spec : ArenaRecurrence run isXor)
    {fn : Kernel} (source : Recurrence fn isXor)
    (arena : ByteArray) (dst src : Nat) (count : UInt32) (hd hs)
    (apart : dst + count.toNat ≤ src ∨ src + count.toNat ≤ dst) :
    run arena dst src count hd hs = arenaResult fn arena dst src count hd hs := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro index
  rw [(spec.result arena dst src count hd hs apart).2, (source.arena_result arena dst src count hd hs).2]

end LeanNative.RV32WriteLoop
