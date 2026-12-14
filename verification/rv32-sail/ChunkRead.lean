import ChunkSlice

open Sail Sail.ArchSem
namespace LeanRV32D.Functions.SingleChunk

theorem fullUpdate {bits : Nat} (value : BitVec bits) :
    (Sail.BitVec.updateSubrange' (0#bits) 0 bits (value.setWidth bits)).setWidth bits = value := by
  simp only [Sail.BitVec.updateSubrange', BitVec.and_zero, BitVec.zero_or, BitVec.zeroExtend,
    BitVec.setWidth_eq, BitVec.shiftLeft_zero]

theorem stored (width : Nat) (size : width = 2 ∨ width = 4) (value : BitVec (8 * width)) :
    store width 1 width 0 1 0 false 0 value = pure (value, true, 0) := by
  rcases size with rfl | rfl
  · exact congrArg (fun data => (pure (data, true, 0) : SailME (Outcome 2) (State 1 2))) (fullUpdate value)
  · exact congrArg (fun data => (pure (data, true, 0) : SailME (Outcome 4) (State 1 4))) (fullUpdate value)

theorem singleFuel {eff : Type} [Effect eff] {state : Type}
    (test : state → FreeM eff Bool) (start next : state) (body : state → FreeM eff state)
    (step : body start = pure next) (done : test next = pure true) :
    untilFuelM 1 test start body = pure next := by
  unfold untilFuelM
  rw [untilFuelM.go.eq_2, step]
  simp only [bind, pure, FreeM.bind, done]
  rfl

private theorem assoc {eff : Type} [Effect eff] {α β γ : Type} (action : FreeM eff α)
    (next : α → FreeM eff β) (last : β → FreeM eff γ) :
    FreeM.bind (FreeM.bind action next) last = FreeM.bind action (fun value => FreeM.bind (next value) last) := by
  induction action with
  | pure => rfl
  | impure call cont ih =>
    simp only [FreeM.bind]
    exact congrArg (FreeM.impure call) (funext ih)

private theorem runLift {α β : Type} (action : SailM α) (next : α → SailME β β) :
    SailME.run (FreeM.bind (liftM action) next) =
      FreeM.bind action (fun value => SailME.run (next value)) := by
  induction action with
  | pure => rfl
  | impure call cont ih => exact congrArg (FreeM.impure call) (funext ih)

private theorem orderOne : misaligned_order 1 = (0, 0, 1) := by rfl
private theorem flags : read_kind_of_flags false false false = pure read_kind.Read_plain := by rfl
private theorem dummy : LeanRV32D.assert true "loop dummy assert" = pure () := by rfl
private theorem offsetZero (addr : BitVec 34) (bytes : Int) :
    BitVec.addInt addr ((↑(0 : Nat) : Int) * bytes) = addr := by
  rw [Int.natCast_zero, Int.zero_mul]
  exact BitVec.add_zero addr

def oneRead (check : Check) (io : IsIO) (device : IORead) (ram : RamRead)
    (access : Access) (priv : Privilege) (paddr : physaddr) (width : Nat) : SailM (Outcome width) := do
  match ← check paddr width access priv with
  | some exc => pure (.Err (paddr, exc))
  | none =>
    if ← io paddr width then
      match ← device access paddr width with
      | .Err failure => pure (.Err failure)
      | .Ok value => pure (.Ok (value, default_meta))
    else
      let (value, _) ← ram .Read_plain access paddr width false
      pure (.Ok (value, default_meta))

theorem singleRead (check : Check) (io : IsIO) (device : IORead) (ram : RamRead)
    (access : Access) (priv : Privilege) (addr : BitVec 34) (width : Nat) (size : width = 2 ∨ width = 4) :
    SailME.run (tailRead check io device ram access priv (.Physaddr addr) width false false false false 1 width) =
      oneRead check io device ram access priv (.Physaddr addr) width := by
  simp only [tailRead, orderOne, flags, dummy, bits_of_physaddr, Int.toNat_zero, Int.toNat_one,
    offsetZero, untilFuelM, untilFuelM.go.eq_2, bind, pure, FreeM.bind, assoc, runLift, oneRead]
  apply congrArg (FreeM.bind (check (.Physaddr addr) width access priv))
  funext permission
  cases permission with
  | some exc => rfl
  | none =>
    simp only [assoc, runLift]
    apply congrArg (FreeM.bind (io (.Physaddr addr) width))
    funext isIO
    cases isIO <;> simp only [Bool.false_eq_true, ↓reduceIte, assoc, runLift]
    · apply congrArg (FreeM.bind (ram .Read_plain access (.Physaddr addr) width false))
      funext data
      erw [stored width size data.1]
      simp only [pure, FreeM.bind, ↓reduceIte, Int.toNat_natCast, BitVec.setWidth_eq]
      erw [BitVec.setWidth_eq data.1]
      rfl
    · apply congrArg (FreeM.bind (device access (.Physaddr addr) width))
      funext result
      cases result with
      | Err => rfl
      | Ok data =>
        simp only [FreeM.bind]
        erw [stored width size data]
        simp only [pure, FreeM.bind, ↓reduceIte, Int.toNat_natCast, BitVec.setWidth_eq]
        erw [BitVec.setWidth_eq data]
        rfl

end LeanRV32D.Functions.SingleChunk
