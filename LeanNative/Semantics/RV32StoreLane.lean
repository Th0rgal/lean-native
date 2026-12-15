import LeanNative.Semantics.RV32StoreTrace
import LeanNative.Semantics.RV32CheckedStores

set_option autoImplicit false

namespace LeanNative.RV32StoreTrace

open RV32Leaf RV32Scalar RV32Memory RV32CheckedStores

structure Lane where
  index : Expr
  value : Expr
  reverse : Bool
  shortBase : Bool

def pointer (base : UInt32) (short : Bool := false) : Expr :=
  let high := Expr.binary .add (.literal 0) (.literal base)
  if short then high else .binary .add high (.literal 0)

def Lane.test (lane : Lane) (bits : Fin 32) (hit : Bool) : Test :=
  ⟨.shift false lane.index bits, .literal 0, hit⟩

def Lane.effect (lane : Lane) (base : UInt32) (policy : Policy) (hit : Bool) : Effect :=
  if hit then
    let address := if lane.reverse then Expr.binary .add lane.index (pointer base)
      else Expr.binary .add (pointer base) lane.index
    ⟨.binary .add address (.literal 0), lane.value⟩
  else ⟨.binary .add (pointer base lane.shortBase) (.literal policy.flag), .literal policy.marker.toUInt32⟩

def Lane.request (lane : Lane) (args : Reg → UInt32) : Request :=
  (lane.index.eval args, (lane.value.eval args).toUInt8)

def Lane.hit (lane : Lane) (args : Reg → UInt32) (policy : Policy) : Bool :=
  decide ((lane.index.eval args).toNat < policy.capacity)

theorem pointer_eval (args : Reg → UInt32) (base : UInt32) (short : Bool) :
    (pointer base short).eval args = base := by
  cases short <;> simp [pointer, Expr.eval, Op.eval]

theorem Lane.test_holds (lane : Lane) (args : Reg → UInt32) (policy : Policy) (bits : Fin 32)
    (extent : policy.capacity = 2^bits.val) : (lane.test bits (lane.hit args policy)).holds args := by
  have test := RV32ArenaGuard.index_test (fun reg => if reg = 12 then 0 else lane.index.eval args) bits
  simp [RV32ArenaGuard.index64] at test
  simp only [Test.holds, Lane.test, Expr.eval, Lane.hit, extent, Bool.false_eq_true, ite_false, test]

theorem Lane.resolve_effect (lane : Lane) (args : Reg → UInt32) (base : UInt32) (policy : Policy) :
    let effect := lane.effect base policy (lane.hit args policy)
    let actual := policy.resolve (lane.request args)
    effect.address.eval args = base + actual.1 ∧ (effect.value.eval args).toUInt8 = actual.2 := by
  unfold Lane.hit Lane.effect Policy.resolve Lane.request
  by_cases inside : (lane.index.eval args).toNat < policy.capacity
  · cases lane.reverse <;> simp [inside, Expr.eval, pointer_eval, Op.eval, UInt32.add_comm]
  · simp [inside, Expr.eval, pointer_eval, Op.eval]

theorem Lane.apply_effect (lane : Lane) (args : Reg → UInt32) (base : UInt32) (policy : Policy) (data : Bytes) :
    Effect.apply args data (lane.effect base policy (lane.hit args policy)) =
      policy.apply base data (lane.request args) := by
  obtain ⟨address, value⟩ := lane.resolve_effect args base policy
  rw [Effect.apply, address, value]; rfl

end LeanNative.RV32StoreTrace
