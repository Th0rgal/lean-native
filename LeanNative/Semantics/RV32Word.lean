import LeanNative.Semantics.RV32Leaf
import Init.Data.BitVec.Lemmas
import Init.Data.UInt.Lemmas

set_option autoImplicit false

namespace LeanNative.RV32Word

abbrev Bytes := UInt32 → UInt8

def load (data : Bytes) (addr : UInt32) : UInt32 :=
  ⟨(data (addr + 3)).toBitVec ++ (data (addr + 2)).toBitVec ++
    (data (addr + 1)).toBitVec ++ (data addr).toBitVec⟩

def store (data : Bytes) (addr value : UInt32) : Bytes := fun index =>
  if index = addr then ⟨value.toBitVec.extractLsb' 0 8⟩
  else if index = addr + 1 then ⟨value.toBitVec.extractLsb' 8 8⟩
  else if index = addr + 2 then ⟨value.toBitVec.extractLsb' 16 8⟩
  else if index = addr + 3 then ⟨value.toBitVec.extractLsb' 24 8⟩
  else data index

theorem load_store (data : Bytes) (addr value : UInt32) :
    load (store data addr value) addr = value := by
  apply UInt32.toBitVec_inj.mp
  simp [load, store]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_cast (by decide)

theorem store_other (data : Bytes) (addr value index : UInt32)
    (h0 : index ≠ addr) (h1 : index ≠ addr + 1)
    (h2 : index ≠ addr + 2) (h3 : index ≠ addr + 3) :
    store data addr value index = data index := by
  simp [store, h0, h1, h2, h3]

theorem load_congr {a b : Bytes} {addr : UInt32}
    (h0 : a addr = b addr) (h1 : a (addr + 1) = b (addr + 1))
    (h2 : a (addr + 2) = b (addr + 2)) (h3 : a (addr + 3) = b (addr + 3)) :
    load a addr = load b addr := by
  simp only [load, h0, h1, h2, h3]

end LeanNative.RV32Word
