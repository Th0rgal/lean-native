import LeanNative.Semantics.RV32ArenaUpdate

set_option autoImplicit false

namespace LeanNative.RV32CheckedStores

open RV32Memory RV32Buffers RV32ArenaGuard RV32CopyRange

structure Policy where
  capacity : Nat
  flag : UInt32
  marker : UInt8
  valid : flag.toNat < capacity

abbrev Request := UInt32 × UInt8

def Policy.resolve (policy : Policy) (request : Request) : Request :=
  if request.1.toNat < policy.capacity then request else (policy.flag, policy.marker)

def Policy.apply (policy : Policy) (base : UInt32) (data : Bytes) (request : Request) : Bytes :=
  let actual := policy.resolve request
  put data (base + actual.1) actual.2

def bigEndian (offset word : UInt32) : List Request :=
  [(offset, (word >>> 24).toUInt8), (offset + 1, (word >>> 16).toUInt8),
   (offset + 2, (word >>> 8).toUInt8), (offset + 3, word.toUInt8)]

structure Kernel (Buffer : Type) (policy : Policy) where
  view : Buffer → ByteArray
  store : Buffer → UInt32 → UInt8 → Buffer
  extent : ∀ buf, (view buf).size = policy.capacity
  byte : ∀ buf index value, view (store buf index value) =
    update (view buf) index value policy.flag policy.marker (by rw [extent]; exact policy.valid)

variable {Buffer : Type} {policy : Policy} {base : UInt32} {data : Bytes}

theorem Kernel.apply_represents (kernel : Kernel Buffer policy) (buf : Buffer)
    (initial : Represents data base (kernel.view buf)) (request : Request) :
    Represents (policy.apply base data request) base (kernel.view (kernel.store buf request.1 request.2)) := by
  rw [kernel.byte, update, Policy.apply, Policy.resolve]
  by_cases inside : request.1.toNat < policy.capacity
  · have bound : request.1.toNat < (kernel.view buf).size := by rw [kernel.extent]; exact inside
    rw [dite_eq_left bound, ite_eq_left inside]
    have result := (put_set initial _ request.2 bound).1
    rw [addr, UInt32.ofNat_toNat] at result
    exact result
  · have outside : ¬request.1.toNat < (kernel.view buf).size := by rw [kernel.extent]; exact inside
    rw [dite_eq_right outside, ite_eq_right inside]
    have result := (put_set initial policy.flag.toNat policy.marker (by rw [kernel.extent]; exact policy.valid)).1
    rw [addr, UInt32.ofNat_toNat] at result
    exact result

theorem Kernel.stream_represents (kernel : Kernel Buffer policy) (buf : Buffer)
    (initial : Represents data base (kernel.view buf)) (requests : List Request) :
    Represents (requests.foldl (policy.apply base) data) base
      (kernel.view (requests.foldl (fun state item => kernel.store state item.1 item.2) buf)) := by
  induction requests generalizing buf data with
  | nil => exact initial
  | cons item rest ih => exact ih _ (kernel.apply_represents buf initial item)

theorem Policy.frame (policy : Policy) (requests : List Request) (address : UInt32)
    (outside : ∀ item ∈ requests, address ≠ base + (policy.resolve item).1) :
    requests.foldl (policy.apply base) data address = data address := by
  induction requests generalizing data with
  | nil => rfl
  | cons item rest ih =>
    rw [List.foldl_cons, ih (fun other mem => outside other (List.mem_cons_of_mem item mem))]
    exact ite_eq_right (outside item List.mem_cons_self)

end LeanNative.RV32CheckedStores
