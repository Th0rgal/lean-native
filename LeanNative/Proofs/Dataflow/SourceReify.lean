import Lean.Elab.Command
import LeanNative.Proofs.Dataflow.SourceBridge

/-! Proof-producing reification of elaborated definitions into `Src`.

`#dataflow_bridge c` reads the elaborated value of `c : UInt64 → T`, reifies it into a source
`s`, and checks `s.kernel nm b` against that value with strict `Expr.equal`. It then emits
declarations that the kernel checks independently of this metaprogram:

* `c.dataflowSource : Src`, the reified source;
* `c.dataflow_denote : ∀ n, c n = c.dataflowSource.denote n`, by `rfl`;
* `c.dataflow_extracts : ∀ n, (extract E n ext).isSome = true`, by `rfl`, so the soundness
  statement is never vacuous;
* `c.dataflow_sound : ∀ n df, extract E n ext = some df →
    some (toValue (c n)) = ResultRel (evalPlan df)`, from `extract_bridge`,

where `E` is `c.dataflowSource.kernel nm b`. The reifier is untrusted: a wrong source fails
the strict comparison or one of the kernel checks. Lean has no term for "the elaborated value
of `c`", so the identification of `E` with that value is the one meta-level step. -/

namespace LeanNative.Dataflow.Source
open Lean hiding Term
open Lean.Elab.Command (CommandElab elabCommand liftCoreM)

private def args (e : Expr) := Semantics.ExprDenote.unfoldApps e []

private def lit? (e : Expr) : Option Nat := match args e with
  | (.const `OfNat.ofNat _, [_, .lit (.natVal k), _]) => some k
  | _ => none

private def term? (e : Expr) : Option Term :=
  if e == indexE then some .index
  else if e == mulE indexE indexE then some .square
  else match args e with
    | (.const `HAdd.hAdd _, [_, _, _, _, _, c]) => (lit? c).map Term.squarePlus
    | _ => none

/-- Structural on the operand subterms of a six-argument operator spine. -/
private def word? : Expr → Option Word
  | .bvar 1 => some .outer
  | .bvar 0 => some .inner
  | .app (.app (.app (.app (.app (.app (.const fn _) _) _) _) _) l) r => do
    let l ← word? l
    let r ← word? r
    match fn with
    | `HAdd.hAdd => some (.add l r)
    | `HSub.hSub => some (.sub l r)
    | `HXor.hXor => some (.xor l r)
    | `HMul.hMul => some (.mul l r)
    | _ => none
  | _ => none

private def step? (e : Expr) : Option Step := match args e with
  | (.const `HAdd.hAdd _, [_, _, _, _, _, t]) => (term? t).map Step.add
  | (.const `HSub.hSub _, [_, _, _, _, _, t]) => (term? t).map Step.sub
  | _ => none

private def producer? : Expr → Option Producer
  | .app (.app (.app (.app (.app (.app (.const `List.zipWith _) _) _) _)
      (.lam x _ (.lam y _ w _) _)) l) r =>
    return .zipWith x y (← word? w) (← producer? l) (← producer? r)
  | e => match args e with
    | (.const `List.map _, [_, _, .lam i _ t _, _]) => (term? t).map (Producer.map i)
    | _ => none

private def src? : Expr → Option Src
  | .app (.app (.app (.app (.const `Prod.mk _) _) _) l) r => return .pair (← src? l) (← src? r)
  | e => match args e with
    | (.const `List.map _, [_, _, .lam i _ t _, _]) => (term? t).map (Src.map i)
    | (.const `List.foldl _, [_, .const `UInt64 [], .lam a _ (.lam x _ w _) _, z, xs]) =>
      return .pipeline (← producer? xs) a x (← word? w) (← lit? z)
    | (.const `List.foldl _, [_, _, .lam a _ (.lam i _ s _) _, z, _]) =>
      return .foldl a i (← step? s) (← lit? z)
    | (.const `List.scanl _, [_, _, .lam a _ (.lam i _ s _) _, z, _]) =>
      return .scanl a i (← step? s) (← lit? z)
    | _ => none

/-! Quotation of sources as Lean terms. -/

private def con (c : Name) (xs : List Expr) : Expr := xs.foldl .app (.const c [])

private def Term.quote : Term → Expr
  | .index => con ``Term.index []
  | .square => con ``Term.square []
  | .squarePlus k => con ``Term.squarePlus [Lean.toExpr k]

private def Word.quote : Word → Expr
  | .outer => con ``Word.outer []
  | .inner => con ``Word.inner []
  | .add l r => con ``Word.add [l.quote, r.quote]
  | .sub l r => con ``Word.sub [l.quote, r.quote]
  | .xor l r => con ``Word.xor [l.quote, r.quote]
  | .mul l r => con ``Word.mul [l.quote, r.quote]

private def Step.quote : Step → Expr
  | .add t => con ``Step.add [t.quote]
  | .sub t => con ``Step.sub [t.quote]

private def Producer.quote : Producer → Expr
  | .map i t => con ``Producer.map [Lean.toExpr i, t.quote]
  | .zipWith x y w l r => con ``Producer.zipWith [Lean.toExpr x, Lean.toExpr y, w.quote, l.quote, r.quote]

private def Src.quote : Src → Expr
  | .map i t => con ``Src.map [Lean.toExpr i, t.quote]
  | .foldl a i s z => con ``Src.foldl [Lean.toExpr a, Lean.toExpr i, s.quote, Lean.toExpr z]
  | .scanl a i s z => con ``Src.scanl [Lean.toExpr a, Lean.toExpr i, s.quote, Lean.toExpr z]
  | .pipeline xs a x w z => con ``Src.pipeline [xs.quote, Lean.toExpr a, Lean.toExpr x, w.quote, Lean.toExpr z]
  | .pair l r => con ``Src.pair [l.quote, r.quote]

/-- `#dataflow_bridge c`, or `#dataflow_bridge c using ext, hext` for a `Reducers` extension
`ext` with `hext : ext.Sound`. -/
syntax (name := dataflowBridge) "#dataflow_bridge " ident (" using " term ", " term)? : command

@[command_elab dataflowBridge] def elabDataflowBridge : CommandElab
  | `(#dataflow_bridge $c:ident $[using $ext?, $hext?]?) => do
    let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo c
    let some (.defnInfo d) := (← getEnv).find? name
      | throwError "#dataflow_bridge: {name} is not a definition"
    let .lam nm (.const `UInt64 []) body .default := d.value
      | throwError "#dataflow_bridge: {name} is not a function of one UInt64"
    let some s := src? body
      | throwError "#dataflow_bridge: {name} is outside the source fragment"
    let some b := [false, true].find? fun b => (s.kernel nm b).equal d.value
      | throwError "#dataflow_bridge: the quoted source differs from the value of {name}"
    if ext?.isNone && (LeanNative.Dataflow.extract d.value 0).isNone then
      throwError "#dataflow_bridge: extract rejects {name}"
    let srcName := name ++ `dataflowSource
    liftCoreM <| addAndCompile <| .defnDecl {
      name := srcName, levelParams := [], type := mkConst ``Src, value := s.quote
      hints := .abbrev, safety := .safe }
    let (ext, hext) ← match ext?, hext? with
      | some e, some h => pure (e, h)
      | _, _ => pure (← `(LeanNative.Dataflow.Extract.noExtensions),
          ← `(LeanNative.Dataflow.Extract.noExtensions_sound))
    let src := mkIdent srcName
    let expr ← `(LeanNative.Dataflow.Source.Src.kernel $(quote nm) $(quote b) $src)
    let ns := mkIdent name
    let root (s : Name) := mkIdent (`_root_ ++ name ++ s)
    elabCommand <| ← `(command|
      theorem $(root `dataflow_denote) : ∀ n, $ns n = LeanNative.Dataflow.Source.Src.denote $src n :=
        fun _ => rfl)
    elabCommand <| ← `(command|
      theorem $(root `dataflow_extracts) :
          ∀ n, (LeanNative.Dataflow.extract $expr n $ext).isSome = true := fun _ => rfl)
    elabCommand <| ← `(command|
      theorem $(root `dataflow_sound) : ∀ (n : UInt64) (df : LeanNative.Dataflow.DataflowPlan),
          LeanNative.Dataflow.extract $expr n $ext = some df →
          some (LeanNative.Dataflow.Source.Shape.toValue (LeanNative.Dataflow.Source.Src.shape $src) ($ns n)) =
            LeanNative.Dataflow.Extract.ResultRel (LeanNative.Dataflow.evalPlan df) :=
        fun _ _ h => LeanNative.Dataflow.Source.extract_bridge $hext (s := $src) _ $ns $(mkIdent (name ++ `dataflow_denote)) rfl h)
  | _ => Lean.Elab.throwUnsupportedSyntax

end LeanNative.Dataflow.Source
