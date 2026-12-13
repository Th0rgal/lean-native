namespace LeanNative.RV32Kernels

def mix (x y : UInt32) : UInt32 := ((x ^^^ y) <<< 7) + x

def mix2 (x y : UInt32) : UInt32 := ((x + y) >>> 3) ^^^ y

def product (x y : UInt32) : UInt32 := x * y

def minimum (x y : UInt32) : UInt32 := min x y

def maximum (x y : UInt32) : UInt32 := max x y

def difference (x y : UInt32) : UInt32 := if x < y then y - x else x - y

def cappedSum (x y : UInt32) : UInt32 := min (x + 7) y

def mixedMax (x y : UInt32) : UInt32 := max (x + y) (x ^^^ y)

def rotate (x y : UInt32) : UInt32 := (x <<< y) ||| (x >>> (32 - y))

def reorder (x y : UInt32) : UInt32 := (x + 17) + y

def maskedRotate (x y : UInt32) : UInt32 := (x <<< (y &&& 31)) ||| (x >>> (32 - (y &&& 31)))

private theorem decreases {count : UInt32} (nonzero : count ≠ 0) : (count - 1).toNat < count.toNat := by
  have nz : count.toNat ≠ 0 := fun eq => nonzero (UInt32.toNat_inj.mp eq)
  have positive : 1 ≤ count := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ count.toNat; omega)
  rw [UInt32.toNat_sub_of_le _ _ positive]
  change count.toNat - 1 < count.toNat
  omega

def foldDown (acc count : UInt32) : UInt32 :=
  if more : count = 0 then acc else foldDown ((acc ^^^ count) + 7) (count - 1)
termination_by count.toNat
decreasing_by exact decreases more

def hashDown (acc count : UInt32) : UInt32 :=
  if more : count = 0 then acc else hashDown ((acc <<< 5) ^^^ count) (count - 1)
termination_by count.toNat
decreasing_by exact decreases more

def seededFold (acc count : UInt32) : UInt32 := foldDown (acc + 17) count

def boundedHash (acc count : UInt32) : UInt32 := hashDown (acc ^^^ 42) (count &&& 255)

end LeanNative.RV32Kernels
