import LeanNative.Dataflow.Source
import LeanNative.Proofs.Dataflow.SourceEval

namespace LeanNative.Dataflow.Source
open Lean

/-! Lean denotation and exact quotation of `Src`. `denote` is ordinary Lean code built from
`List.map`, `List.foldl`, `List.scanl` and `List.zipWith`; `toExpr` is its elaborated `Expr`.
A reified definition is linked to both by kernel `rfl`, never by an evaluator. -/

def Shape.Ty : Shape → Type
  | .scalar => UInt64
  | .vector => List UInt64
  | .pair l r => l.Ty × r.Ty

def Shape.toValue : (s : Shape) → s.Ty → Extract.Value
  | .scalar, x => .scalar x
  | .vector, xs => .vector xs
  | .pair l r, (x, y) => .pair (l.toValue x) (r.toValue y)

def Term.denote : Term → Nat → UInt64
  | .index, i => UInt64.ofNat i
  | .square, i => UInt64.ofNat i * UInt64.ofNat i
  | .squarePlus k, i => UInt64.ofNat i * UInt64.ofNat i + OfNat.ofNat k

def Word.denote : Word → UInt64 → UInt64 → UInt64
  | .outer, a, _ => a
  | .inner, _, b => b
  | .add l r, a, b => l.denote a b + r.denote a b
  | .sub l r, a, b => l.denote a b - r.denote a b
  | .xor l r, a, b => l.denote a b ^^^ r.denote a b
  | .mul l r, a, b => l.denote a b * r.denote a b

def Step.denote : Step → UInt64 → Nat → UInt64
  | .add t, a, i => a + t.denote i
  | .sub t, a, i => a - t.denote i

def Producer.denote : Producer → UInt64 → List UInt64
  | .map _ t, n => (List.range n.toNat).map t.denote
  | .zipWith _ _ zip l r, n => List.zipWith zip.denote (l.denote n) (r.denote n)

def Src.shape : Src → Shape
  | .map .. | .scanl .. => .vector
  | .foldl .. | .pipeline .. => .scalar
  | .pair l r => .pair l.shape r.shape

def Src.denote : (s : Src) → UInt64 → s.shape.Ty
  | .map _ t, n => (List.range n.toNat).map t.denote
  | .foldl _ _ step z, n => (List.range n.toNat).foldl step.denote (OfNat.ofNat z : UInt64)
  | .scanl _ _ step z, n => (List.range n.toNat).scanl step.denote (OfNat.ofNat z : UInt64)
  | .pipeline xs _ _ step z, n => (xs.denote n).foldl step.denote (OfNat.ofNat z : UInt64)
  | .pair l r, n => (l.denote n, r.denote n)

/-! Quotation. `borrowed` selects the compiler's `Nat` binder annotation. -/

def word : Expr := .const `UInt64 []

/-- An application spine; `unfoldApps` inverts it. -/
def apps (f : Expr) (args : List Expr) : Expr := args.foldl .app f

def natTy (borrowed : Bool) : Expr :=
  if borrowed then .mdata ⟨[(`borrowed, .ofBool true)]⟩ (.const `Nat []) else .const `Nat []

def Shape.tyExpr : Shape → Expr
  | .scalar => word
  | .vector => .app (.const `List [.zero]) word
  | .pair l r => apps (.const `Prod [.zero, .zero]) [l.tyExpr, r.tyExpr]

def lit (k : Nat) : Expr :=
  apps (.const `OfNat.ofNat [.zero])
    [word, .lit (.natVal k), .app (.const `UInt64.instOfNat []) (.lit (.natVal k))]

def bin (fn inst base : Name) (x y : Expr) : Expr :=
  apps (.const fn [.zero, .zero, .zero])
    [word, word, word, apps (.const inst [.zero]) [word, .const base []], x, y]

def addE := bin `HAdd.hAdd `instHAdd `instAddUInt64
def subE := bin `HSub.hSub `instHSub `instSubUInt64
def mulE := bin `HMul.hMul `instHMul `instMulUInt64

def indexE : Expr := .app (.const `UInt64.ofNat []) (.bvar 0)
def rangeE : Expr := .app (.const `List.range []) (.app (.const `UInt64.toNat []) (.bvar 0))

def Term.toExpr : Term → Expr
  | .index => indexE
  | .square => mulE indexE indexE
  | .squarePlus k => addE (mulE indexE indexE) (lit k)

def Word.toExpr : Word → Expr
  | .outer => .bvar 1
  | .inner => .bvar 0
  | .add l r => addE l.toExpr r.toExpr
  | .sub l r => subE l.toExpr r.toExpr
  | .xor l r => bin `HXor.hXor `instHXorOfXorOp `instXorOpUInt64 l.toExpr r.toExpr
  | .mul l r => mulE l.toExpr r.toExpr

def Step.toExpr : Step → Expr
  | .add t => addE (.bvar 1) t.toExpr
  | .sub t => subE (.bvar 1) t.toExpr

def Producer.toExpr (b : Bool) : Producer → Expr
  | .map i t => apps (.const `List.map [.zero, .zero])
      [natTy b, word, .lam i (natTy b) t.toExpr .default, rangeE]
  | .zipWith x y zip l r => apps (.const `List.zipWith [.zero, .zero, .zero])
      [word, word, word, .lam x word (.lam y word zip.toExpr .default) .default,
        l.toExpr b, r.toExpr b]

def Src.toExpr (b : Bool) : Src → Expr
  | .map i t => (Producer.map i t).toExpr b
  | .foldl a i step z => apps (.const `List.foldl [.zero, .zero])
      [word, natTy b, .lam a word (.lam i (natTy b) step.toExpr .default) .default, lit z, rangeE]
  | .scanl a i step z => apps (.const `List.scanl [.zero, .zero])
      [word, natTy b, .lam a word (.lam i (natTy b) step.toExpr .default) .default, lit z, rangeE]
  | .pipeline xs a x step z => apps (.const `List.foldl [.zero, .zero])
      [word, word, .lam a word (.lam x word step.toExpr .default) .default, lit z, xs.toExpr b]
  | .pair l r => apps (.const `Prod.mk [.zero, .zero])
      [l.shape.tyExpr, r.shape.tyExpr, l.toExpr b, r.toExpr b]

/-- The closed kernel `fun n : UInt64 => body`. -/
def Src.kernel (n : Name) (b : Bool) (s : Src) : Expr := .lam n word (s.toExpr b) .default

end LeanNative.Dataflow.Source
