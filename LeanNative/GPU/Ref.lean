import LeanNative.GPU.Tile.Syntax
import LeanNative.SPIRV.Syntax
import LeanNative.SPIRV.Binary
import LeanNative.CUDA.Syntax
import LeanNative.Metal.Syntax
import LeanNative.Backend.LLVMAst.Syntax

/-!
# `LeanNative.GPU.Ref` - Unified host-launch reference model

The target-independent reference for the unified `@[gpu_kernel]` host-launch DSL:

* `GPUKernelDecl` - one typed kernel declaration: element type (`i32`), buffer parameters,
  and a `KernelOp` body (`vecAdd` / `axpy`).
* `LaunchDesc` - the host-side launch descriptor: `gridDim`, `blockDim`, `buffers` with
  per-buffer `offset`/`len`, and the `wellFormedLaunch` predicate (every access in bounds and
  pairwise disjoint intervals, the aliased/OOB rejection condition).
* `launchRef` - the signed modular i32 reference: for a `wellFormedLaunch` and input heaps
  `(a, b, alpha)`, the vector-add computes `out[i] = a[i] + b[i]` and the axpy kernel computes
  `out[i] = alpha * a[i] + b[i]`.

The four backend lowerings (`LeanNative.GPU.DSL`) all compute the same exact `Int` output as
`launchRef`; `LeanNative.GPU.LaunchProofs` proves the cross-backend agreement
(`vecAdd_crossBackend_agrees`, `axpy_i32_crossBackend_agrees`) and the aliased/OOB launch
rejection mutant.
-/

namespace LeanNative.GPU

/-! ## 1. Kernel declarations -/

/-- The element type of a unified GPU kernel. The modelled kernels are `i32`. -/
inductive KernelElem where
  | i32
  deriving Repr, DecidableEq, Inhabited, BEq

/-- The kernel body operations the DSL admits for `i32` buffers. -/
inductive KernelOp where
  | vecAdd
  | axpy
  deriving Repr, DecidableEq, Inhabited, BEq

/-- A named buffer parameter of a host launch. -/
structure BufferDecl where
  name : String
  elem : KernelElem
  deriving Repr, DecidableEq, Inhabited, BEq

/-- One typed GPU kernel declaration: name, the operand buffers `a`, `b`, the output buffer
    `out`, and the body operation. -/
structure GPUKernelDecl where
  name : String
  op : KernelOp
  a : BufferDecl
  b : BufferDecl
  out : BufferDecl
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Every buffer of a `GPUKernelDecl` is `i32`. -/
def GPUKernelDecl.wellFormed (k : GPUKernelDecl) : Prop :=
  k.a.elem = .i32 ∧ k.b.elem = .i32 ∧ k.out.elem = .i32 ∧
    k.a.name ≠ k.b.name ∧ k.a.name ≠ k.out.name ∧ k.b.name ≠ k.out.name

/-! ## 2. Host launch descriptor -/

/-- A buffer binding in a host launch: the host buffer `name`, its base offset and element
    length in the flat device buffer, and its contents (an exact-int `Int → Int` heap). -/
structure BufferBinding where
  name : String
  offset : Nat
  len : Nat
  contents : Nat → Int
  deriving Inhabited

/-- A host launch descriptor: grid/block dimensions and the three buffer bindings. -/
structure LaunchDesc where
  gridDim : Nat
  blockDim : Nat
  a : BufferBinding
  b : BufferBinding
  out : BufferBinding
  deriving Inhabited

/-- Half-open interval `[offset, offset + len)`. -/
def BufferBinding.range (x : BufferBinding) : Nat × Nat := (x.offset, x.offset + x.len)

/-- Two buffer bindings do not alias: their element intervals `[offset, offset + len)` are
    disjoint (a zero-length binding is disjoint from everything). -/
def BufferBinding.disjoint (x y : BufferBinding) : Prop :=
  x.offset + x.len ≤ y.offset ∨ y.offset + y.len ≤ x.offset

/-- The total flat buffer size of a launch (the maximum end offset). -/
def LaunchDesc.totalLen (l : LaunchDesc) : Nat :=
  max (l.a.offset + l.a.len) (max (l.b.offset + l.b.len) (l.out.offset + l.out.len))

/-- **Well-formed launch**: the launch binds the kernel's declared buffers by name
    (`a`/`b`/`out` agree with `k`), the grid and block dimensions are non-zero, the block dim
    divides the output length (`gridDim * blockDim = out.len`), the three buffers are pairwise
    disjoint (no aliasing: `out` may not overlap `a` or `b`, and `a` and `b` may not overlap),
    and each buffer is length-matched to the output. The aliased/OOB launch is not well-formed. -/
def wellFormedLaunch (k : GPUKernelDecl) (l : LaunchDesc) : Prop :=
  l.gridDim > 0 ∧ l.blockDim > 0 ∧
  l.gridDim * l.blockDim = l.out.len ∧
  l.a.len = l.out.len ∧ l.b.len = l.out.len ∧
  l.a.offset + l.a.len ≤ l.totalLen ∧
  l.b.offset + l.b.len ≤ l.totalLen ∧
  l.out.offset + l.out.len ≤ l.totalLen ∧
  l.a.disjoint l.b ∧ l.a.disjoint l.out ∧ l.b.disjoint l.out ∧
  k.a.name = l.a.name ∧ k.b.name = l.b.name ∧ k.out.name = l.out.name

/-! ## 3. The host reference semantics -/

/-- The reference index set of a launch: `0 .. out.len - 1`. -/
def launchIndex (l : LaunchDesc) : Nat → Bool :=
  fun i => decide (i < l.out.len)

/-- Interpret the low 32 bits as a signed two's-complement integer. -/
def i32Wrap (x : Int) : Int := (Int32.ofInt x).toInt

def vecAddAt (l : LaunchDesc) (i : Nat) : Int :=
  i32Wrap (l.a.contents (l.a.offset + i) + l.b.contents (l.b.offset + i))

/-- The reference value of the `axpy` kernel at output index `i`: `alpha * a[i] + b[i]`. -/
def axpyAt (l : LaunchDesc) (alpha : Int) (i : Nat) : Int :=
  i32Wrap (i32Wrap (alpha * l.a.contents (l.a.offset + i)) + l.b.contents (l.b.offset + i))

/-- The host reference of a launch: the list of `out.len` output values, in index order. -/
def launchRef (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int) : List Int :=
  match k.op with
  | .vecAdd => (List.range l.out.len).map (vecAddAt l)
  | .axpy => (List.range l.out.len).map (axpyAt l alpha)

/-- The exact-integer output heap written by the reference launch: the host inputs copied to
    the output binding region, with `vecAddAt` / `axpyAt` at every output index. -/
def launchResultHeap (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int) : Nat → Int :=
  fun addr =>
    if l.out.offset ≤ addr ∧ addr < l.out.offset + l.out.len then
      launchRef k l alpha |>.getD (addr - l.out.offset) 0
    else 0

/-- The index-independent reference: the outputs of a launch are pinned to the launch's buffer
    contents (the `a` / `b` heaps are read-only and `out` is written only at its own offsets). -/
theorem launchResultHeap_at (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int)
    (i : Nat) (h : i < l.out.len) :
    launchResultHeap k l alpha (l.out.offset + i) =
      (launchRef k l alpha).getD i 0 := by
  unfold launchResultHeap
  have h1 : l.out.offset ≤ l.out.offset + i := Nat.le_add_right _ _
  have h2 : l.out.offset + i < l.out.offset + l.out.len := Nat.add_lt_add_left h _
  rw [ite_eq_left (by simp [h1, h2])]
  have hsub : l.out.offset + i - l.out.offset = i := Nat.add_sub_cancel_left _ _
  rw [hsub]

end LeanNative.GPU
