import LeanNative.Semantics.RV32StoreLane

set_option autoImplicit false

namespace LeanNative.RV32StoreTrace

open RV32Leaf RV32Scalar RV32Memory RV32CheckedStores RV32Buffers

structure Quad where
  first : Lane
  second : Lane
  third : Lane
  last : Lane
  cost : Bool → Bool → Bool → Bool → Nat

def Quad.expected (plan : Quad) (base : UInt32) (policy : Policy) (bits : Fin 32)
    (first second third last : Bool) : Summary :=
  ⟨[plan.first.test bits first, ⟨.input 10, pointer base, true⟩, plan.second.test bits second,
      plan.third.test bits third, plan.last.test bits last],
    [plan.first.effect base policy first, plan.second.effect base policy second,
      plan.third.effect base policy third, plan.last.effect base policy last], pointer base⟩

def Quad.check (plan : Quad) (pc : UInt32) (bytes : List UInt8) (base : UInt32) (policy : Policy)
    (bits : Fin 32) : Bool :=
  decide (pc.toNat % 2 = 0 ∧ pc.toNat + bytes.length ≤ 2^32 ∧ policy.capacity = 2^bits.val ∧
    base.toNat + policy.capacity ≤ 2^32 ∧ ∀ first second third last : Bool,
      scan (image pc bytes) (plan.cost first second third last) pc Expr.input [first, true, second, third, last] =
        some (plan.expected base policy bits first second third last))

def Quad.requests (plan : Quad) (args : Reg → UInt32) : List Request :=
  [plan.first.request args, plan.second.request args, plan.third.request args, plan.last.request args]

def Quad.fuel (plan : Quad) (args : Reg → UInt32) (policy : Policy) : Nat :=
  plan.cost (plan.first.hit args policy) (plan.second.hit args policy)
    (plan.third.hit args policy) (plan.last.hit args policy)

def bigEndianPlan : Quad where
  first := ⟨.input 11, .shift false (.input 12) 24, false, false⟩
  second := ⟨.binary .add (.input 11) (.literal 1), .shift false (.input 12) 16, true, true⟩
  third := ⟨.binary .add (.input 11) (.literal 2), .shift false (.input 12) 8, true, true⟩
  last := ⟨.binary .add (.input 11) (.literal 3), .input 12, false, true⟩
  cost first second third last := 28 + first.toNat + 2 * second.toNat + 2 * third.toNat + last.toNat

theorem bigEndian_requests (args : Reg → UInt32) :
    bigEndianPlan.requests args = bigEndian (args 11) (args 12) := by rfl

variable {plan : Quad} {pc base : UInt32} {bytes : List UInt8} {policy : Policy} {bits : Fin 32}
  {fetch : Fetch} {args : Reg → UInt32} {writable : Writable}

theorem Quad.loaded (checked : plan.check pc bytes base policy bits = true)
    (loaded : Loaded fetch pc bytes) (ptr : args 10 = base) (readable : Writable) (data : Bytes)
    (access : ∀ request ∈ plan.requests args, writable (base + (policy.resolve request).1) = true) :
    ∃ out, RV32Permissions.run fetch readable writable (plan.fuel args policy) ⟨⟨pc, args⟩, data⟩ =
      some ⟨⟨args 1 &&& 0xfffffffe, out⟩, (plan.requests args).foldl (policy.apply base) data⟩ ∧
      out 10 = base ∧ ∀ reg, temporary reg = false → out reg = args reg := by
  obtain ⟨_, _, extent, _, paths⟩ := of_decide_eq_true checked
  have path := paths (plan.first.hit args policy) (plan.second.hit args policy)
    (plan.third.hit args policy) (plan.last.hit args policy)
  have valid : (plan.expected base policy bits (plan.first.hit args policy) (plan.second.hit args policy)
      (plan.third.hit args policy) (plan.last.hit args policy)).Valid args writable := by
    constructor
    · simp only [expected, List.forall_mem_cons]
      refine ⟨plan.first.test_holds args policy bits extent, ?_, plan.second.test_holds args policy bits extent,
        plan.third.test_holds args policy bits extent, plan.last.test_holds args policy bits extent, by simp⟩
      simp [Test.holds, Expr.eval, pointer_eval, ptr]
    · simp only [expected, List.forall_mem_cons, Lane.resolve_effect]
      simp only [requests, List.forall_mem_cons] at access
      exact ⟨access.1, access.2.1, access.2.2.1, access.2.2.2.1, by simp⟩
  obtain ⟨out, ran, result, kept⟩ := loaded_trace loaded path args readable writable data valid
  simp only [expected, List.foldl_cons, List.foldl_nil, Lane.apply_effect, pointer_eval] at ran result
  exact ⟨out, ran, result, kept⟩

end LeanNative.RV32StoreTrace
