import LeanNative.Backend.LLVMAst.Syntax

/-!
# Gate 0 countdown target template (`LeanNative.Backend.CountdownTarget`)

Untrusted pure generator of a countdown specialization template over a real `LLVMFn`, plus an
exact structural equality check of a candidate against the template reconstructed from the same
inputs.

A later obligation must connect this exact emitted AST to small-step semantics. Source/step
correspondence and slow-function wellformedness are later independent obligations. Nothing here
is promoted, and nothing here is a semantic certificate.
-/

namespace LeanNative.Countdown

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

/-- Word expression evaluated as `step(acc, pred)` on the scalar path. No calls. -/
inductive WordExpr where
  | acc
  | pred
  | lit : UInt64 → WordExpr
  | add : WordExpr → WordExpr → WordExpr
  | sub : WordExpr → WordExpr → WordExpr
  | mul : WordExpr → WordExpr → WordExpr
  | xor : WordExpr → WordExpr → WordExpr
  | shl : WordExpr → WordExpr → WordExpr
  deriving Repr, DecidableEq, Inhabited

/-- Why a template was refused. Eligibility, collisions, and entry shape are checked here;
wellformedness of the slow body is not. -/
inductive Reject where
  | unsupportedAbi
  | unsupportedSignature
  | unsupportedAttributes
  | nameCollision
  | invalidIdentifier
  | noncanonicalEntry
  | invalidPredecessorChange
  deriving Repr, DecidableEq, Inhabited

private def destination : LLVMInstr → Option RegName
  | .alloca d _ _ => some d
  | .load d _ _ _ _ _ => some d
  | .add d _ _ _ _ => some d
  | .sub d _ _ _ _ => some d
  | .mul d _ _ _ _ => some d
  | .udiv d _ _ _ _ => some d
  | .sdiv d _ _ _ _ => some d
  | .urem d _ _ _ => some d
  | .srem d _ _ _ => some d
  | .and_ d _ _ _ => some d
  | .or_ d _ _ _ => some d
  | .xor d _ _ _ => some d
  | .shl d _ _ _ _ => some d
  | .lshr d _ _ _ _ => some d
  | .ashr d _ _ _ _ => some d
  | .icmp d _ _ _ _ => some d
  | .fadd d _ _ _ => some d
  | .fsub d _ _ _ => some d
  | .fmul d _ _ _ => some d
  | .fdiv d _ _ _ => some d
  | .fcmp d _ _ _ _ => some d
  | .zext d _ _ _ => some d
  | .sext d _ _ _ => some d
  | .trunc d _ _ _ => some d
  | .bitcast d _ _ _ => some d
  | .inttoptr d _ _ _ => some d
  | .ptrtoint d _ _ _ => some d
  | .getelementptr d _ _ _ _ _ => some d
  | .select d _ _ _ _ => some d
  | .call d _ _ _ _ _ _ => d
  | .atomicrmw d _ _ _ _ _ _ _ => some d
  | .insertelement d _ _ _ _ _ _ => some d
  | .extractelement d _ _ _ _ _ => some d
  | .shufflevector d _ _ _ _ _ _ => some d
  | .insertvalue d _ _ _ _ _ => some d
  | .extractvalue d _ _ _ => some d
  | .vbin d _ _ _ _ _ => some d
  | .store _ _ _ _ _ _ => none

/-- The printer emits unquoted identifiers. Restrict to named locals and symbols.
    Inserting blocks must not disturb LLVM's numbering of unnamed values. -/
private def validId (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    (c.isAlpha || c == '_' || c == '.') &&
      cs.all fun d => d.isAlphanum || d == '_' || d == '.'

/-- Labels and registers share LLVM's local namespace. Reserve even unused cd.t indices. -/
private def localNames (fn : LLVMFn) : List String :=
  fn.params.map (·.name) ++ fn.blocks.flatMap fun b =>
    b.label :: (b.phis.map (·.dst) ++ b.body.filterMap destination)

private def anyTarget (t : Terminator) (test : BlockLabel → Bool) : Bool :=
  match t with
  | .br l => test l
  | .condBr _ a b => test a || test b
  | .switch _ _ d xs => test d || xs.any (fun arm => test arm.2)
  | .ret _ | .unreachable => false

private def canonicalEntry (fn : LLVMFn) : Bool :=
  match fn.blocks with
  | [] => false
  | b :: rest =>
    b.label == "entry" && rest.all (·.label != "entry") &&
    -- Prepending the guard moves the original entry out of the LLVM entry position.
    -- Do not turn a static allocation into a dynamic one on a recursive path.
    !(b.body.any fun i => i matches .alloca ..) &&
    fn.blocks.all fun src => !anyTarget src.term (· == "entry")

/-- Only entry gains an incoming edge. Every old outgoing edge, including one from
entry to a phi block, survives. Check incoming labels against the original CFG. -/
private def predecessorChangeOk (fn : LLVMFn) : Bool :=
  fn.blocks.all fun b =>
    if b.label == "entry" then b.phis.isEmpty
    else b.phis.all fun phi =>
      phi.incomings.all fun (_, l) =>
        fn.blocks.any fun src => src.label == l && anyTarget src.term (· == b.label)

private def i64w : LLVMType := .int .i64

def c64 (n : UInt64) : Operand :=
  .constInt .i64 n.toBitVec

abbrev Emit := StateM (Array LLVMInstr)

def emit (mk : RegName → LLVMInstr) : Emit Operand := do
  let code ← get
  let dst := s!"cd.t{code.size}"
  set (code.push (mk dst))
  return .reg dst

/-- Each child runs once, left to right. The array length supplies fresh SSA indices. -/
def binary (mk : RegName → Operand → Operand → LLVMInstr)
    (left right : Emit Operand) : Emit Operand := do
  let a ← left
  let b ← right
  emit fun dst => mk dst a b

def emitWord : WordExpr → Emit Operand
  | .acc => pure (.reg "cd.acc")
  | .pred => pure (.reg "cd.n1")
  | .lit n => pure (c64 n)
  | .add a b => binary (fun d => .add d .none .i64) (emitWord a) (emitWord b)
  | .sub a b => binary (fun d => .sub d .none .i64) (emitWord a) (emitWord b)
  | .mul a b => binary (fun d => .mul d .none .i64) (emitWord a) (emitWord b)
  | .xor a b => binary (fun d => .xor d .i64) (emitWord a) (emitWord b)
  | .shl a b => do
    let x ← emitWord a
    let y ← emitWord b
    let amt ← emit fun d => .and_ d .i64 y (c64 63)
    emit fun d => .shl d .none .i64 x amt

def template (ptr seed : RegName) (step : WordExpr) : List LLVMBlock :=
  let (next, code) := (emitWord step).run #[]
  [{ label := "cd.entry"
     body := [
       .ptrtoint "cd.bits" 0 (.reg ptr) .i64,
       .and_ "cd.tag" .i64 (.reg "cd.bits") (c64 1),
       .icmp "cd.isOdd" .ne i64w (.reg "cd.tag") (c64 0)]
     term := .condBr (.reg "cd.isOdd") "cd.odd" "entry" },
   { label := "cd.odd"
     body := [.lshr "cd.n0" false .i64 (.reg "cd.bits") (c64 1)]
     term := .br "cd.loop" },
   { label := "cd.loop"
     phis := [
       { dst := "cd.n", ty := i64w
         incomings := [(.reg "cd.n0", "cd.odd"), (.reg "cd.n1", "cd.body")] },
       { dst := "cd.acc", ty := i64w
         incomings := [(.reg seed, "cd.odd"), (next, "cd.body")] }]
     body := [.icmp "cd.zero" .eq i64w (.reg "cd.n") (c64 0)]
     term := .condBr (.reg "cd.zero") "cd.exit" "cd.body" },
   { label := "cd.body"
     body := .sub "cd.n1" .none .i64 (.reg "cd.n") (c64 1) :: code.toList
     term := .br "cd.loop" },
   { label := "cd.exit", term := .ret (some (i64w, .reg "cd.acc")) }]

/-- The caller supplies eligibility for the integral, 64-bit Lean pointer ABI.
On refusal return the unchanged slow function with a reason. -/
def generate (slow : LLVMFn) (eligible : Bool) (step : WordExpr) :
    Option (LLVMFn × Option Reject) := do
  if !eligible then return (slow, some .unsupportedAbi)
  let [p, seed] := slow.params | return (slow, some .unsupportedSignature)
  if slow.cc != .ccc || slow.retTy != i64w || p.ty != .ptr 0 || seed.ty != i64w then
    return (slow, some .unsupportedSignature)
  if slow.retExtAttr.isSome || !p.attrs.isEmpty || !seed.attrs.isEmpty then
    return (slow, some .unsupportedAttributes)
  if !canonicalEntry slow then return (slow, some .noncanonicalEntry)
  let names := localNames slow
  if !validId slow.name || !names.all validId then return (slow, some .invalidIdentifier)
  if names.any (·.startsWith "cd.") || !decide names.Nodup then
    return (slow, some .nameCollision)
  -- Never let an old dangling branch become a new predecessor of a generated block.
  if slow.blocks.any (fun b => anyTarget b.term (·.startsWith "cd.")) ||
      !predecessorChangeOk slow then
    return (slow, some .invalidPredecessorChange)
  return ({ slow with blocks := template p.name seed.name step ++ slow.blocks }, none)

/-- Reconstruct and compare the entire function, including the original slow blocks.
A rejected input has no template to compare against. -/
def check (slow : LLVMFn) (eligible : Bool) (step : WordExpr) (candidate : LLVMFn) : Option Bool :=
  match generate slow eligible step with
  | some (expected, none) => some (decide (candidate = expected))
  | _ => none

/-- An accepted `generate` result is exactly the template prepended to the slow function. -/
theorem generate_accept_shape {slow fn : LLVMFn} {step : WordExpr}
    (h : generate slow true step = some (fn, none)) :
    ∃ p seed, slow.params = [p, seed] ∧
      fn = { slow with blocks := template p.name seed.name step ++ slow.blocks } := by
  unfold generate at h
  split at h
  · simp at h
  split at h
  · rename_i p seed hp
    refine ⟨p, seed, hp, ?_⟩
    repeat (split at h <;> try simp at h)
    exact h.symm
  · simp at h

/-- A successful `check` certifies the candidate has the same generated shape. -/
theorem check_true_shape {slow candidate : LLVMFn} {step : WordExpr}
    (h : check slow true step candidate = some true) :
    ∃ p seed, slow.params = [p, seed] ∧
      candidate = { slow with blocks := template p.name seed.name step ++ slow.blocks } := by
  unfold check at h
  split at h
  · rename_i expected hgen
    obtain ⟨p, seed, hp, he⟩ := generate_accept_shape hgen
    exact ⟨p, seed, hp, by simpa [he] using h⟩
  · simp at h

/- Structural regression tests. The slow path uses t0 and a legal entry → join edge. -/
private def input : LLVMParam := { name := "p", ty := .ptr 0 }
private def initial : LLVMParam := { name := "seed", ty := i64w }
private def firstBlock : LLVMBlock := {
  label := "entry"
  body := [.ptrtoint "t0" 0 (.reg "p") .i64]
  term := .br "join"
}
private def incoming : PhiNode := {
  dst := "addr", ty := i64w, incomings := [(.reg "t0", "entry")]
}
private def joinBlock : LLVMBlock := {
  label := "join"
  phis := [incoming]
  body := [.add "sum" .none .i64 (.reg "addr") (.reg "seed")]
  term := .ret (some (i64w, .reg "sum"))
}
private def exampleFn : LLVMFn := {
  name := "f", retTy := i64w, params := [input, initial], blocks := [firstBlock, joinBlock]
}
private def stepAdd : WordExpr := .add .acc .pred

private def accepted : LLVMFn :=
  match generate exampleFn true stepAdd with
  | some (fn, none) => fn
  | _ => exampleFn

#guard check exampleFn true stepAdd accepted == some true
#guard accepted.blocks.drop 5 == exampleFn.blocks
#guard decide (localNames accepted).Nodup
#guard check exampleFn true (.xor .acc .pred) accepted == some false

-- The old artifact must fail even if only a slow instruction changed.
private def revised : LLVMFn :=
  { exampleFn with blocks := [firstBlock,
    { joinBlock with body := [.sub "sum" .none .i64 (.reg "addr") (.reg "seed")] }] }

#guard check revised true stepAdd accepted == some false

private def wrongTag : LLVMFn :=
  { accepted with blocks := accepted.blocks.map fun b =>
      { b with body := b.body.map fun
        | .and_ d .i64 x _ => .and_ d .i64 x (c64 2)
        | i => i } }

#guard check exampleFn true stepAdd wrongTag == some false
#guard generate exampleFn false stepAdd == some (exampleFn, some .unsupportedAbi)
#guard check exampleFn false stepAdd accepted == none

private def refused (fn : LLVMFn) (why : Reject) : Bool :=
  generate fn true stepAdd == some (fn, some why)

#guard refused { exampleFn with name := "2invalid" } .invalidIdentifier
#guard refused { exampleFn with params := [{ input with name := "0" }, initial] } .invalidIdentifier
#guard refused { exampleFn with params := [] } .unsupportedSignature
#guard refused { exampleFn with params := [input] } .unsupportedSignature
#guard refused { exampleFn with params := [input, initial, { initial with name := "extra" }] }
  .unsupportedSignature
#guard refused { exampleFn with params := [input, { initial with ty := .int .i32 }] }
  .unsupportedSignature
#guard refused { exampleFn with params := [{ input with ty := .ptr 1 }, initial] }
  .unsupportedSignature
#guard refused { exampleFn with cc := .fastcc } .unsupportedSignature
#guard refused { exampleFn with retExtAttr := some .zeroext } .unsupportedAttributes
#guard refused { exampleFn with params := [input, { initial with attrs := [.noundef] }] }
  .unsupportedAttributes
#guard refused { exampleFn with params := [input, { initial with name := "cd.extra" }] }
  .nameCollision
#guard refused { exampleFn with blocks := [firstBlock, { joinBlock with label := "cd.odd" }] }
  .nameCollision
#guard refused { exampleFn with blocks := [firstBlock,
  { joinBlock with phis := [{ incoming with dst := "cd.acc" }] }] } .nameCollision
#guard refused { exampleFn with blocks := [firstBlock,
  { joinBlock with body := [.add "cd.t0" .none .i64 (c64 1) (c64 2)] }] } .nameCollision
#guard refused { exampleFn with blocks := [joinBlock, firstBlock] } .noncanonicalEntry
#guard refused { exampleFn with blocks := [
  { firstBlock with body := .alloca "tmp" i64w 8 :: firstBlock.body }, joinBlock] }
  .noncanonicalEntry
#guard refused { exampleFn with blocks := [firstBlock, { joinBlock with term := .br "entry" }] }
  .noncanonicalEntry
#guard refused { exampleFn with blocks := [
  { firstBlock with phis := [{ dst := "x", ty := i64w, incomings := [] }] }, joinBlock] }
  .invalidPredecessorChange
#guard refused { exampleFn with blocks := [firstBlock,
  { joinBlock with phis := [{ incoming with incomings := [(c64 0, "join")] }] }] }
  .invalidPredecessorChange

#guard refused { exampleFn with blocks := [firstBlock, { joinBlock with term := .br "cd.loop" }] }
  .invalidPredecessorChange

/-- An accepted `generate` result also records the facts its acceptance checks established:
neither parameter name starts with `cd.`, and the slow function starts with a block labelled
`entry`. -/
theorem generate_accept_facts {slow fn : LLVMFn} {step : WordExpr}
    (h : generate slow true step = some (fn, none)) :
    ∃ p seed, slow.params = [p, seed] ∧
      fn = { slow with blocks := template p.name seed.name step ++ slow.blocks } ∧
      p.name.startsWith "cd." = false ∧ seed.name.startsWith "cd." = false ∧
      ∃ b rest, slow.blocks = b :: rest ∧ b.label = "entry" := by
  unfold generate at h
  split at h
  · simp at h
  split at h
  · rename_i p seed hp
    refine ⟨p, seed, hp, ?_⟩
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    rename_i hcan
    dsimp only at h
    split at h; · simp at h
    split at h; · simp at h
    rename_i hcoll
    split at h; · simp at h
    simp at h
    refine ⟨h.symm, ?_⟩
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hcoll
    have hany := hcoll.1
    simp [localNames, hp] at hany
    refine ⟨by simpa using hany.1, by simpa using hany.2.1, ?_⟩
    unfold canonicalEntry at hcan
    revert hcan
    cases hb : slow.blocks with
    | nil => simp
    | cons b rest =>
      intro hcan
      simp only [Bool.not_eq_true] at hcan
      exact ⟨b, rest, rfl, by simp at hcan; exact hcan.1.1.1⟩
  · simp at h

/-- A successful `check` yields the generated shape together with the non-collision and entry facts
that `generate` established. -/
theorem check_true_facts {slow candidate : LLVMFn} {step : WordExpr}
    (h : check slow true step candidate = some true) :
    ∃ p seed, slow.params = [p, seed] ∧
      candidate = { slow with blocks := template p.name seed.name step ++ slow.blocks } ∧
      p.name.startsWith "cd." = false ∧ seed.name.startsWith "cd." = false ∧
      ∃ b rest, slow.blocks = b :: rest ∧ b.label = "entry" := by
  unfold check at h
  split at h
  · rename_i expected hgen
    obtain ⟨p, seed, hp, he, hpn, hsn, hentry⟩ := generate_accept_facts hgen
    exact ⟨p, seed, hp, by simpa [he] using h, hpn, hsn, hentry⟩
  · simp at h

/-- An accepted `generate` result has two parameters with distinct names: both names are in
`localNames slow`, which acceptance requires to be duplicate-free. -/
theorem generate_accept_params_distinct {slow fn : LLVMFn} {step : WordExpr}
    (h : generate slow true step = some (fn, none)) :
    ∃ p seed, slow.params = [p, seed] ∧ p.name ≠ seed.name := by
  unfold generate at h
  split at h
  · simp at h
  split at h
  · rename_i p seed hp
    refine ⟨p, seed, hp, ?_⟩
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    dsimp only at h
    split at h; · simp at h
    split at h; · simp at h
    rename_i hcoll
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hcoll
    have hnd := hcoll.2
    simp [localNames, hp] at hnd
    exact hnd.1.1
  · simp at h

/-- A successful `check` yields two parameters with distinct names. -/
theorem check_true_params_distinct {slow candidate : LLVMFn} {step : WordExpr}
    (h : check slow true step candidate = some true) :
    ∃ p seed, slow.params = [p, seed] ∧ p.name ≠ seed.name := by
  unfold check at h
  split at h
  · rename_i expected hgen
    exact generate_accept_params_distinct hgen
  · simp at h

end LeanNative.Countdown
