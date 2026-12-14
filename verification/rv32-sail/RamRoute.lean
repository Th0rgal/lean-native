import RamFetch

set_option autoImplicit false

namespace LeanNative.RV32Sail

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions

def clintQuery (address : BitVec 34) (width : Nat) : SailM Bool := do
  if BitVec.toNatInt (← readReg Register.mhartid) ≥b 4095 then pure false
  else
    let start := BitVec.toNatInt address
    pure ((33554432 ≤b start) && (start + width ≤b 33603584))

def routeQuery (address : BitVec 34) (width : Nat) : SailM Bool := do
  let clint ← clintQuery address width
  let start := BitVec.toNatInt address
  let signature := (201326592 ≤b start) && (start + width ≤b 201326624)
  pure (clint || (signature || ((← within_htif_readable (.Physaddr address) width) && (1 ≤b width))))

def routeAnswer (hart : BitVec 32) (htif : Option (BitVec 34)) (query : SailM Bool) : Option Bool :=
  match query with
  | .impure (.inl (.ok (.regRead .mhartid none))) next =>
    match next hart with
    | .impure (.inl (.ok (.regRead .htif_tohost_base none))) finish =>
      match finish htif with
      | .pure result => some result
      | _ => none
    | _ => none
  | _ => none

theorem route_ram (address : BitVec 34) (width : Nat) (hart : BitVec 32)
    (clint : address.toNat < 33554432 ∨ 33603584 < address.toNat + width)
    (signature : address.toNat < 201326592 ∨ 201326624 < address.toNat + width) :
    routeAnswer hart none (routeQuery address width) = some false := by
  have convert : BitVec.toNatInt address = (address.toNat : Int) := rfl
  unfold routeQuery clintQuery
  have outside (base limit : Int) (miss : (address.toNat : Int) < base ∨ limit < address.toNat + (width : Int)) :
      ((base ≤b BitVec.toNatInt address) && (BitVec.toNatInt address + width ≤b limit)) = false := by
    rw [convert]
    rcases miss with before | after
    · rw [decide_eq_false (Int.not_le.mpr before), Bool.false_and]
    · rw [decide_eq_false (Int.not_le.mpr after), Bool.and_false]
  simp only [outside 33554432 33603584 (by omega), outside 201326592 201326624 (by omega), ite_self]
  rfl

theorem route_devices :
    routeAnswer 0 none (routeQuery 33554432 4) = some true ∧
    routeAnswer 4095 none (routeQuery 33554432 4) = some false ∧
    routeAnswer 0 none (routeQuery 201326592 2) = some true ∧
    routeAnswer 0 (some 0x20000) (routeQuery 0x20000 4) = some true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def routedRead (memory : Physical) (hart : BitVec 32) (htif : Option (BitVec 34))
    (address : BitVec 34) (width : Nat) : RamEffect.Output width :=
  match routeAnswer hart htif (routeQuery address width) with
  | some false => readFetch memory address width
  | _ => throw Sail.Error.Exit

theorem routed_response (memory : Physical) (hart : BitVec 32) (address : BitVec 34) {width : Nat}
    (valid : width = 2 ∨ width = 4)
    (clint : address.toNat < 33554432 ∨ 33603584 < address.toNat + width)
    (signature : address.toNat < 201326592 ∨ 201326624 < address.toNat + width) :
    routedRead memory hart none address width = match answer memory (RamEffect.request address width) with
      | .ok (value, _) => pure (value, ())
      | .error () => throw Sail.Error.Exit := by
  unfold routedRead
  rw [route_ram address width hart clint signature]
  exact read_response memory address valid

theorem htif_denied (memory : Physical) :
    routedRead memory 0 (some 0x20000) 0x20000 4 = throw Sail.Error.Exit := by rfl

end LeanNative.RV32Sail
