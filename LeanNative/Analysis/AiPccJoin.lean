import LeanNative.Analysis.AiPcc
import LeanNative.Semantics.HeapAndPrim

/-!
# `AiPcc` over `LNIR0` join points (`LeanNative.Analysis.AiPccJoin`)

Connects the reduced-product domain of `LeanNative.Analysis.AiPcc` to real `LNIR0.Code`, with the
abstract invariants living at the `jp` / `jmp` cutpoints:

1. `JpCert`: the certificate an **untrusted** solver proposes: one abstract environment per
   join-point id (the loop invariant at that cutpoint) and the parameter ids of that join point.
2. `ana`: the **single-pass checker**.  It walks the code once (structural recursion, so linear in
   the code size); every `jp` body is checked once under its certified invariant, every `jmp`
   checks its arguments against the target invariant, and every declaration checks the captured
   environment against it.  The nesting of `jp` bodies is the weak topological ordering: each
   `jp` is a component head and its body the component.  `ana` returns the code with every
   `guard` whose condition the invariant proves replaced by its fast path (`none` = rejected).
3. `solve`: a fuel-bounded untrusted fixpoint solver with widening at the join points
   (`Abst.widen`; every widening step either keeps a component or moves it to top, so the
   per-join-point `Abst.rank` strictly drops on every change).

Concretization: `AVal a o` says that if `a` claims *initialized*, the variable is bound to an
`i64` word whose value lies in `a`; `Gam n ρ env` lifts it to the variables below `n`.
Soundness (`LeanNative.Proofs.Passes.AiPccJoinProofs`) is stated against `OmniEval`.

Scope: `certify` does not require `jmp` targets to be bound by an enclosing `jp`.  An unbound
`jmp` has no `OmniEval` derivation (no closure is found), so the refinement holds for it
trivially; the checker only compares its arguments with the certificate and keeps it unchanged.
-/

namespace LeanNative.Analysis.AiPccJoin

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Analysis

/-! ## Concretization against `LNIR0` values -/

/-- An abstract value covers an optional runtime value: when it claims initialized, the value is
    an `i64` word inside the product. -/
def AVal (a : Abst) (o : Option Val) : Prop :=
  a.init = .init → ∃ bv : BitVec 64, o = some (.word .i64 bv) ∧ a.mem bv.toNat true

/-- An abstract environment covers a variable environment on the variables below `n`. -/
def Gam (n : Nat) (ρ : AEnv) (env : VarEnv) : Prop :=
  ∀ x, x < n → AVal (ρ x) (env.lookup? x)

/-! ## The certificate -/

/-- Join-point certificate: the abstract invariant and parameter ids of every join point. -/
structure JpCert where
  n : Nat
  inv : JoinPointId → AEnv
  params : JoinPointId → List VarId

/-! ## Abstract transfers on `LNIR0` -/

/-- Read a variable (variables outside the checked range are unknown). -/
def rd (n : Nat) (ρ : AEnv) (x : VarId) : Abst := if x < n then ρ x else Abst.top

/-- Does the product claim an initialized value? -/
def isInit (a : Abst) : Bool := a.init == .init

/-- A binary word transfer, applied only when both operands are known `i64` words. -/
def bin (f : Abst → Abst → Abst) (a b : Abst) : Abst :=
  if isInit a && isInit b then f a b else Abst.top

/-- Abstract literal. -/
def litA : Lit → Abst
  | .word .i64 bits => Abst.ofConst bits.toNat
  | _ => Abst.top

/-- Abstract primitive operation (`copy`, and `i64` `band` / `add` / `sub`; others are unknown). -/
def opA (n : Nat) (ρ : AEnv) : PrimOp → List VarId → Abst
  | .copy, [a] => if isInit (rd n ρ a) then rd n ρ a else Abst.top
  | .band .i64, [a, b] => bin Abst.band (rd n ρ a) (rd n ρ b)
  | .add .i64, [a, b] => bin Abst.add (rd n ρ a) (rd n ρ b)
  | .sub .i64, [a, b] => bin Abst.sub (rd n ρ a) (rd n ρ b)
  | _, _ => Abst.top

/-- Smallest word a `Tnum` can represent: its known-1 bits. -/
def tnumMin (t : Tnum) : Nat := t.value &&& wnot t.mask

/-- Guard discharge: does the abstract environment prove the `LNIR0` guard true? -/
def gdA (n : Nat) (ρ : AEnv) : GuardCond → Bool
  | .constBool b => b
  | .wordUlt .i64 a b =>
    isInit (rd n ρ a) && isInit (rd n ρ b) &&
      decide (tnumMax (rd n ρ a).tnum < tnumMin (rd n ρ b).tnum)
  | .nonZero .i64 a => isInit (rd n ρ a) && tnumMin (rd n ρ a).tnum != 0
  | .conj g1 g2 => gdA n ρ g1 && gdA n ρ g2
  | _ => false

/-- `jmp` check: every argument is below the target invariant at the matching parameter. -/
def argsLe (n : Nat) (ρ J : AEnv) : List VarId → List VarId → Bool
  | [], [] => true
  | p :: ps, a :: as => (rd n ρ a).leB (J p) && argsLe n ρ J ps as
  | _, _ => false

/-- `jp` declaration check: the parameters match the certificate and the captured environment is
    below the invariant on every non-parameter variable. -/
def declOk (C : JpCert) (ρ : AEnv) (id : JoinPointId) (params : List Param) : Bool :=
  params.map (·.id) == C.params id &&
    (List.range C.n).all fun x => (params.map (·.id)).contains x || (ρ x).leB (C.inv id x)

/-! ## The single-pass checker -/

/-- Check `c` under `ρ`; on success return `c` with every proved guard replaced by its fast path. -/
def ana (C : JpCert) : AEnv → Code → Option Code
  | ρ, .letLit dst ty lit k => (ana C (ρ.set dst (litA lit)) k).map (.letLit dst ty lit ·)
  | ρ, .letOp dst ty op args k =>
    (ana C (ρ.set dst (opA C.n ρ op args)) k).map (.letOp dst ty op args ·)
  | ρ, .alloc dst tag objs sc k => (ana C (ρ.set dst Abst.top) k).map (.alloc dst tag objs sc ·)
  | ρ, .reuse dst slot tag objs sc k =>
    (ana C (ρ.set dst Abst.top) k).map (.reuse dst slot tag objs sc ·)
  | ρ, .rcInc src m k => (ana C ρ k).map (.rcInc src m ·)
  | ρ, .rcDec src m k => (ana C ρ k).map (.rcDec src m ·)
  | ρ, .call dst ty fn args k => (ana C (ρ.set dst Abst.top) k).map (.call dst ty fn args ·)
  | _, .cases _ _ _ => none
  | ρ, .jp id params body k =>
    if declOk C ρ id params then
      match ana C (C.inv id) body, ana C ρ k with
      | some b, some k' => some (.jp id params b k')
      | _, _ => none
    else none
  | ρ, .jmp id args => if argsLe C.n ρ (C.inv id) (C.params id) args then some (.jmp id args) else none
  | ρ, .guard cond fast fb =>
    if gdA C.n ρ cond then ana C ρ fast
    else
      match ana C ρ fast, ana C ρ fb with
      | some f, some g => some (.guard cond f g)
      | _, _ => none
  | _, .ret x => some (.ret x)
  | _, .unreachable => some .unreachable

/-! ## Join-point environments: elision and good-standing -/

mutual
/-- The elided join-point closure (its body replaced by the checker's output). -/
def eE (C : JpCert) : JPEntry → JPEntry
  | .mk id ps cap cj body => .mk id ps cap (eL C cj) ((ana C (C.inv id) body).getD body)

/-- `eE` over a join-point environment. -/
def eL (C : JpCert) : List JPEntry → List JPEntry
  | [] => []
  | e :: r => eE C e :: eL C r
end

mutual
/-- A runtime join-point closure agrees with the certificate. -/
def GoodE (C : JpCert) : JPEntry → Prop
  | .mk id ps cap cj body =>
    ps.map (·.id) = C.params id ∧
      (∀ x, x < C.n → x ∉ ps.map (·.id) → AVal (C.inv id x) (cap.lookup? x)) ∧
      (ana C (C.inv id) body).isSome = true ∧ GoodL C cj

/-- Every closure of a join-point environment agrees with the certificate. -/
def GoodL (C : JpCert) : List JPEntry → Prop
  | [] => True
  | e :: r => GoodE C e ∧ GoodL C r
end

/-! ## Untrusted solver with widening at the join points -/

/-- Parameter ids of every join point declared in `c` (first declaration wins). -/
def collectParams : Code → List (JoinPointId × List VarId)
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => collectParams k
  | .jp id params body k => (id, params.map (·.id)) :: (collectParams body ++ collectParams k)
  | .guard _ f g => collectParams f ++ collectParams g
  | _ => []

/-- Per-variable contributions `(jp, var, value)` to the join-point invariants in one run;
    bodies of join points not yet `known` are skipped (their invariant is not yet seeded). -/
def gather (C : JpCert) (known : List JoinPointId) : AEnv → Code → List (JoinPointId × VarId × Abst)
  | ρ, .letLit dst _ lit k => gather C known (ρ.set dst (litA lit)) k
  | ρ, .letOp dst _ op args k => gather C known (ρ.set dst (opA C.n ρ op args)) k
  | ρ, .alloc dst _ _ _ k | ρ, .reuse dst _ _ _ _ k | ρ, .call dst _ _ _ k =>
    gather C known (ρ.set dst Abst.top) k
  | ρ, .rcInc _ _ k | ρ, .rcDec _ _ k => gather C known ρ k
  | ρ, .jp id params body k =>
    let ids := params.map (·.id)
    ((List.range C.n).filterMap fun x => if ids.contains x then none else some (id, x, ρ x)) ++
      (if known.contains id then gather C known (C.inv id) body else []) ++ gather C known ρ k
  | ρ, .jmp id args => ((C.params id).zip args).map fun (p, a) => (id, p, rd C.n ρ a)
  | ρ, .guard cond f g =>
    if gdA C.n ρ cond then gather C known ρ f else gather C known ρ f ++ gather C known ρ g
  | _, _ => []

/-- One solver round: join the contributions, then widen against the previous invariant. -/
def step (C : JpCert) (known : List JoinPointId) (cs : List (JoinPointId × VarId × Abst)) :
    JoinPointId → AEnv :=
  fun id x =>
    match (cs.filter fun c => c.1 == id && c.2.1 == x).map (·.2.2) with
    | [] => C.inv id x
    | v :: vs =>
      let j := vs.foldl Abst.join v
      if known.contains id then Abst.widen (C.inv id x) (Abst.join (C.inv id x) j) else j

/-- Fuel-bounded solver: iterate widened rounds until the invariants of every join point in `ids`
    are stable (terminates by fuel; widening makes stabilization fast). -/
def solveAux (n : Nat) (ids : List JoinPointId) (P : JoinPointId → List VarId) (ρ0 : AEnv)
    (c : Code) : Nat → (JoinPointId → AEnv) → List JoinPointId → JpCert
  | 0, J, _ => ⟨n, J, P⟩
  | fuel + 1, J, known =>
    let C : JpCert := ⟨n, J, P⟩
    let cs := gather C known ρ0 c
    let J' := step C known cs
    let known' := known ++ cs.map (·.1)
    if known'.all known.contains &&
        ids.all fun id => (List.range n).all fun x => decide (J' id x = J id x) then C
    else solveAux n ids P ρ0 c fuel J' known'

/-- Propose a certificate for `c` under entry environment `ρ0`. -/
def solve (n : Nat) (ρ0 : AEnv) (c : Code) (fuel : Nat) : JpCert :=
  let ps := collectParams c
  solveAux n (ps.map (·.1)) (fun id => ((ps.find? (·.1 == id)).map (·.2)).getD []) ρ0 c fuel
    (fun _ => AEnv.top) []

/-- The PCC verdict: the certificate checks and `c'` is the guard-elided code. -/
def certify (C : JpCert) (ρ0 : AEnv) (c : Code) : Option Code := ana C ρ0 c

/-! ## Positive witness: a `jp` / `jmp` loop with a shift-mask guard -/

/-- `i64` word literal. -/
def wlit (k : Nat) : Lit := .word .i64 (BitVec.ofNat 64 k)

/-- `i64` join-point parameter. -/
def wparam (x : VarId) : Param := { id := x, ty := .scalar .i64 }

/-- `c := 64; jp 7 (p) := { x := p &&& 63; guard (x <u c) { jmp 7 [p + 1] } { unreachable } };
    jmp 7 [0]`: the guard is a loop-carried shift-mask bound that the certificate discharges at the
    `jp` cutpoint without unrolling. -/
def maskLoop (mask : Nat) : Code :=
  .letLit 0 (.scalar .i64) (wlit 0) <| .letLit 1 (.scalar .i64) (wlit 64) <|
  .jp 7 [wparam 2]
    (.letLit 3 (.scalar .i64) (wlit mask) <| .letOp 4 (.scalar .i64) (.band .i64) [2, 3] <|
      .guard (.wordUlt .i64 4 1)
        (.letLit 5 (.scalar .i64) (wlit 1) <| .letOp 6 (.scalar .i64) (.add .i64) [2, 5] <|
          .jmp 7 [6])
        .unreachable)
    (.jmp 7 [0])

/-- Does the code still contain an `LNIR0.guard` (cases alternatives are not inspected)? -/
def hasGuard : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => hasGuard k
  | .jp _ _ body k => hasGuard body || hasGuard k
  | .guard _ _ _ => true
  | _ => false

/-- The witness: mask `63`. -/
def witnessLoop : Code := maskLoop 63

/-- The solver's certificate for the witness. -/
def witnessCert : JpCert := solve 8 AEnv.top witnessLoop 8

/-- Doubling loop `p := p + p` from `1`.  Without widening the solver does not converge: the joined
    interval of `p` keeps growing (`WInt.size` increases without bound across rounds) even though
    its tnum already reaches `⊤` by round 4.  Widening at the cutpoint moves the interval straight
    to `⊤`, so the invariant stabilizes and the shift-mask guard is still elided. -/
def doublingLoop : Code :=
  .letLit 0 (.scalar .i64) (wlit 1) <| .letLit 1 (.scalar .i64) (wlit 64) <|
  .jp 7 [wparam 2]
    (.letLit 3 (.scalar .i64) (wlit 63) <| .letOp 4 (.scalar .i64) (.band .i64) [2, 3] <|
      .guard (.wordUlt .i64 4 1)
        (.letOp 6 (.scalar .i64) (.add .i64) [2, 2] <| .jmp 7 [6])
        .unreachable)
    (.jmp 7 [0])

/-- A forged certificate that claims the loop variable stays `0` at the cutpoint. -/
def forgedCert : JpCert :=
  { witnessCert with inv := fun id => (witnessCert.inv id).set 2 (Abst.ofConst 0) }

/-! ## Terminating positive witness

`maskLoop` has no exit (its body ends in `jmp` or `unreachable`), so it has no `OmniEval`
derivation and any refinement stated about it holds vacuously.  `countLoop` is the reachable,
terminating witness: it runs `i = 0, 1, 2, ...` up to `limit` and returns `i`. -/

/-- Number of `LNIR0.guard` nodes (cases alternatives are not inspected). -/
def guardCount : Code → Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => guardCount k
  | .jp _ _ body k => guardCount body + guardCount k
  | .guard _ f g => guardCount f + guardCount g + 1
  | _ => 0

/-- `c := 64; lim := limit; jp 7 (i) := { guard (i <u lim) { x := i &&& 63;
    guard (x <u c) { jmp 7 [i + 1] } { unreachable } } { ret i } }; jmp 7 [0]`. -/
def countLoop (limit : Nat) : Code :=
  .letLit 0 (.scalar .i64) (wlit 0) <| .letLit 1 (.scalar .i64) (wlit 64) <|
  .letLit 7 (.scalar .i64) (wlit limit) <|
  .jp 7 [wparam 2]
    (.guard (.wordUlt .i64 2 7)
      (.letLit 3 (.scalar .i64) (wlit 63) <| .letOp 4 (.scalar .i64) (.band .i64) [2, 3] <|
        .guard (.wordUlt .i64 4 1)
          (.letLit 5 (.scalar .i64) (wlit 1) <| .letOp 6 (.scalar .i64) (.add .i64) [2, 5] <|
            .jmp 7 [6])
          .unreachable)
      (.ret 2))
    (.jmp 7 [0])

/-- The terminating witness: counts to `3` and returns `3`. -/
def termWitnessLoop : Code := countLoop 3

/-- The solver's certificate for the terminating witness. -/
def termWitnessCert : JpCert := solve 8 AEnv.top termWitnessLoop 8

/-- The expected certified output: the inner shift-mask guard is elided, the exit guard is kept. -/
def termWitnessOpt : Code :=
  .letLit 0 (.scalar .i64) (wlit 0) <| .letLit 1 (.scalar .i64) (wlit 64) <|
  .letLit 7 (.scalar .i64) (wlit 3) <|
  .jp 7 [wparam 2]
    (.guard (.wordUlt .i64 2 7)
      (.letLit 3 (.scalar .i64) (wlit 63) <| .letOp 4 (.scalar .i64) (.band .i64) [2, 3] <|
        .letLit 5 (.scalar .i64) (wlit 1) <| .letOp 6 (.scalar .i64) (.add .i64) [2, 5] <|
          .jmp 7 [6])
      (.ret 2))
    (.jmp 7 [0])

/-- Mutant of the exit bound (`4` instead of `3`): terminates but returns `4`. -/
def termMutantLoop : Code := countLoop 4

end LeanNative.Analysis.AiPccJoin
