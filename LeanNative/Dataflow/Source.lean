namespace LeanNative.Dataflow.Source
open Lean

/-! Typed source syntax for the extracted fragment. The syntax is data only: its Lean
denotation, its quotation as the elaborated `Expr`, and every bridge theorem live in
`LeanNative.Proofs.Dataflow` (the repository forbids inductive declarations there, so only
the types are in the core). -/

inductive Shape where
  | scalar
  | vector
  | pair (l r : Shape)

/-- Callback bodies under the `Nat` index binder. -/
inductive Term where
  | index
  | square
  | squarePlus (k : Nat)

/-- Pure word expressions under two `UInt64` binders; `outer` is the first one. -/
inductive Word where
  | outer
  | inner
  | add (l r : Word)
  | sub (l r : Word)
  | xor (l r : Word)
  | mul (l r : Word)

/-- Range fold steps `fun a i => a + t i` and `fun a i => a - t i`. -/
inductive Step where
  | add (t : Term)
  | sub (t : Term)

inductive Producer where
  | map (i : Name) (t : Term)
  | zipWith (x y : Name) (zip : Word) (l r : Producer)

/-- Binder names are kept so that `toExpr` reproduces the elaborated term exactly. -/
inductive Src where
  | map (i : Name) (t : Term)
  | foldl (a i : Name) (step : Step) (seed : Nat)
  | scanl (a i : Name) (step : Step) (seed : Nat)
  | pipeline (xs : Producer) (a x : Name) (step : Word) (seed : Nat)
  | pair (l r : Src)

end LeanNative.Dataflow.Source
