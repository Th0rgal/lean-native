import LeanNative.Proofs.Passes.InlOwnSyn

/-!
# Equations of the inlining pass (`LeanNative.Proofs.Passes.InlOwnEq`)

`inlineCode n` unfolded one constructor at a time, for every depth `n` (the call case at depth
`n + 1`, where the eligible callee is renamed, inlined at depth `n`, and closed by splicing or a
return join point), its `cases` form through `ilAlts`/`ilOpt`, and `grows`: the fresh-name
counters only grow.
-/

namespace LeanNative.Proofs.Passes.InlOwn
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.InlineCases

/-! ## Equations of `inlineCode` -/

section Eqns
variable (n : Nat) (decls : List Decl) (nv nj : Nat)

theorem il_letLit (d : VarId) (t : LNIRType) (l : Lit) (k : Code) :
    inlineCode n decls nv nj (.letLit d t l k) =
      (.letLit d t l (inlineCode n decls nv nj k).1, (inlineCode n decls nv nj k).2) := by
  cases n <;> simp only [inlineCode, inlineCodeRound]

theorem il_letOp (d : VarId) (t : LNIRType) (op : PrimOp) (as : List VarId) (k : Code) :
    inlineCode n decls nv nj (.letOp d t op as k) =
      (.letOp d t op as (inlineCode n decls nv nj k).1, (inlineCode n decls nv nj k).2) := by
  cases n <;> simp only [inlineCode, inlineCodeRound]

theorem il_alloc (d : VarId) (tag : Nat) (os : List VarId) (ss : List (VarId × ScalarTy)) (k : Code) :
    inlineCode n decls nv nj (.alloc d tag os ss k) =
      (.alloc d tag os ss (inlineCode n decls nv nj k).1, (inlineCode n decls nv nj k).2) := by
  cases n <;> simp only [inlineCode, inlineCodeRound]

theorem il_reuse (d s : VarId) (tag : Nat) (os : List VarId) (ss : List (VarId × ScalarTy)) (k : Code) :
    inlineCode n decls nv nj (.reuse d s tag os ss k) =
      (.reuse d s tag os ss (inlineCode n decls nv nj k).1, (inlineCode n decls nv nj k).2) := by
  cases n <;> simp only [inlineCode, inlineCodeRound]

theorem il_rcInc (s : VarId) (m : Nat) (k : Code) :
    inlineCode n decls nv nj (.rcInc s m k) =
      (.rcInc s m (inlineCode n decls nv nj k).1, (inlineCode n decls nv nj k).2) := by
  cases n <;> simp only [inlineCode, inlineCodeRound]

theorem il_rcDec (s : VarId) (m : Nat) (k : Code) :
    inlineCode n decls nv nj (.rcDec s m k) =
      (.rcDec s m (inlineCode n decls nv nj k).1, (inlineCode n decls nv nj k).2) := by
  cases n <;> simp only [inlineCode, inlineCodeRound]

theorem il_jp (i : JoinPointId) (ps : List Param) (b k : Code) :
    inlineCode n decls nv nj (.jp i ps b k) =
      (.jp i ps (inlineCode n decls nv nj b).1
        (inlineCode n decls (inlineCode n decls nv nj b).2.1 (inlineCode n decls nv nj b).2.2 k).1,
        (inlineCode n decls (inlineCode n decls nv nj b).2.1 (inlineCode n decls nv nj b).2.2 k).2) := by
  cases n <;> simp only [inlineCode, inlineCodeRound]

theorem il_guard (g : GuardCond) (f r : Code) :
    inlineCode n decls nv nj (.guard g f r) =
      (.guard g (inlineCode n decls nv nj f).1
        (inlineCode n decls (inlineCode n decls nv nj f).2.1 (inlineCode n decls nv nj f).2.2 r).1,
        (inlineCode n decls (inlineCode n decls nv nj f).2.1 (inlineCode n decls nv nj f).2.2 r).2) := by
  cases n <;> simp only [inlineCode, inlineCodeRound]

theorem il_jmp (i : JoinPointId) (as : List VarId) :
    inlineCode n decls nv nj (.jmp i as) = (.jmp i as, nv, nj) := by
  cases n <;> simp only [inlineCode, inlineCodeRound]

theorem il_ret (s : VarId) : inlineCode n decls nv nj (.ret s) = (.ret s, nv, nj) := by
  cases n <;> simp only [inlineCode, inlineCodeRound]

theorem il_unreachable : inlineCode n decls nv nj .unreachable = (.unreachable, nv, nj) := by
  cases n <;> simp only [inlineCode, inlineCodeRound]

end Eqns

/-- `inlineCode n` mapped over alternatives, threading the counters. -/
def ilAlts (n : Nat) (decls : List Decl) : Nat → Nat → List (Alt Code) → List (Alt Code) × Nat × Nat
  | nv, nj, [] => ([], nv, nj)
  | nv, nj, .ctorAlt t ob sb b :: rest =>
    (.ctorAlt t ob sb (inlineCode n decls nv nj b).1 ::
      (ilAlts n decls (inlineCode n decls nv nj b).2.1 (inlineCode n decls nv nj b).2.2 rest).1,
      (ilAlts n decls (inlineCode n decls nv nj b).2.1 (inlineCode n decls nv nj b).2.2 rest).2)
  | nv, nj, .litAlt l b :: rest =>
    (.litAlt l (inlineCode n decls nv nj b).1 ::
      (ilAlts n decls (inlineCode n decls nv nj b).2.1 (inlineCode n decls nv nj b).2.2 rest).1,
      (ilAlts n decls (inlineCode n decls nv nj b).2.1 (inlineCode n decls nv nj b).2.2 rest).2)

/-- `inlineCode n` on an optional default branch. -/
def ilOpt (n : Nat) (decls : List Decl) (nv nj : Nat) : Option Code → Option Code × Nat × Nat
  | none => (none, nv, nj)
  | some c => (some (inlineCode n decls nv nj c).1, (inlineCode n decls nv nj c).2)

theorem ilAlts_zero (decls : List Decl) : ∀ nv nj alts, ilAlts 0 decls nv nj alts = (alts, nv, nj)
  | _, _, [] => rfl
  | nv, nj, .ctorAlt _ _ _ _ :: rest => by simp only [ilAlts, inlineCode, ilAlts_zero decls nv nj rest]
  | nv, nj, .litAlt _ _ :: rest => by simp only [ilAlts, inlineCode, ilAlts_zero decls nv nj rest]

theorem ilAlts_succ (n : Nat) (decls : List Decl) :
    ∀ nv nj alts, ilAlts (n + 1) decls nv nj alts = inlineAltListRound (inlineCode n) decls nv nj alts
  | _, _, [] => rfl
  | nv, nj, .ctorAlt _ _ _ _ :: rest => by
    simp only [ilAlts, inlineAltListRound, inlineAltRound, inlineCode, ilAlts_succ n decls _ _ rest]
  | nv, nj, .litAlt _ _ :: rest => by
    simp only [ilAlts, inlineAltListRound, inlineAltRound, inlineCode, ilAlts_succ n decls _ _ rest]

theorem il_cases (n : Nat) (decls : List Decl) (nv nj : Nat) (s : VarId) (alts : List (Alt Code))
    (d : Option Code) : inlineCode n decls nv nj (.cases s alts d) =
      (.cases s (ilAlts n decls nv nj alts).1
        (ilOpt n decls (ilAlts n decls nv nj alts).2.1 (ilAlts n decls nv nj alts).2.2 d).1,
        (ilOpt n decls (ilAlts n decls nv nj alts).2.1 (ilAlts n decls nv nj alts).2.2 d).2) := by
  cases n with
  | zero => cases d <;> simp only [inlineCode, ilAlts_zero, ilOpt]
  | succ n =>
    cases d <;> simp only [inlineCode, inlineCodeRound, ilAlts_succ, ilOpt, inlineOptRound]

theorem il_call (n : Nat) (decls : List Decl) (nv nj : Nat) (dst : VarId) (ty : LNIRType) (fn : String)
    (args : List VarId) (k : Code) :
    inlineCode (n+1) decls nv nj (.call dst ty fn args k) =
      let K := inlineCode (n+1) decls nv nj k
      match decls.find? (fun d => d.name == fn && !d.recursive && d.params.length == args.length &&
          d.retTy == ty) with
      | none => (.call dst ty fn args K.1, K.2)
      | some callee =>
        let B := inlineCode n (decls.filter (·.name != fn)) (K.2.1 + 1 + callee.maxVar + 1)
          (K.2.2 + 1 + callee.body.maxJp + 1) (shiftCode (K.2.1 + 1) (K.2.2 + 1) callee.body)
        let cs := (callee.params.zip args).map fun (p, a) => (p.id + (K.2.1 + 1), p.ty, a)
        match spliceSingleRet? dst ty K.1 B.1 with
        | some direct => (bindCopies cs direct, B.2)
        | none => (.jp (B.2.2 + 1) [{ id := dst, name := "inl_ret", ty := ty }] K.1
            (bindCopies cs (replaceRetWithJmp (B.2.2 + 1) B.1)), B.2.1, B.2.2 + 2) := by
  simp only [inlineCode, inlineCodeRound]
  split
  · next h => simp only [h]
  · next callee h =>
    simp only [h]
    split
    · next d h2 => simp only [h2]
    · next h2 => simp only [h2]

theorem il_call_zero (decls : List Decl) (nv nj : Nat) (dst : VarId) (ty : LNIRType) (fn : String)
    (args : List VarId) (k : Code) :
    inlineCode 0 decls nv nj (.call dst ty fn args k) = (.call dst ty fn args k, nv, nj) := rfl

/-! ## Counters only grow -/

/-- The fresh-name counters returned by `inlineCode` are at least the input ones. -/
def Grows (n : Nat) : Prop :=
  ∀ decls nv nj c, nv ≤ (inlineCode n decls nv nj c).2.1 ∧ nj ≤ (inlineCode n decls nv nj c).2.2

mutual
theorem growsAlts (n : Nat) (ih : Grows n) : ∀ decls nv nj alts,
    nv ≤ (ilAlts (n+1) decls nv nj alts).2.1 ∧ nj ≤ (ilAlts (n+1) decls nv nj alts).2.2
  | _, _, _, [] => by simp [ilAlts]
  | decls, nv, nj, .ctorAlt _ _ _ b :: rest => by
    have h1 := growsCode n ih decls nv nj b
    have h2 := growsAlts n ih decls (inlineCode (n+1) decls nv nj b).2.1 (inlineCode (n+1) decls nv nj b).2.2 rest
    simp only [ilAlts]; omega
  | decls, nv, nj, .litAlt _ b :: rest => by
    have h1 := growsCode n ih decls nv nj b
    have h2 := growsAlts n ih decls (inlineCode (n+1) decls nv nj b).2.1 (inlineCode (n+1) decls nv nj b).2.2 rest
    simp only [ilAlts]; omega

theorem growsCode (n : Nat) (ih : Grows n) : Grows (n+1)
  | decls, nv, nj, .letLit _ _ _ k => by rw [il_letLit]; exact growsCode n ih decls nv nj k
  | decls, nv, nj, .letOp _ _ _ _ k => by rw [il_letOp]; exact growsCode n ih decls nv nj k
  | decls, nv, nj, .alloc _ _ _ _ k => by rw [il_alloc]; exact growsCode n ih decls nv nj k
  | decls, nv, nj, .reuse _ _ _ _ _ k => by rw [il_reuse]; exact growsCode n ih decls nv nj k
  | decls, nv, nj, .rcInc _ _ k => by rw [il_rcInc]; exact growsCode n ih decls nv nj k
  | decls, nv, nj, .rcDec _ _ k => by rw [il_rcDec]; exact growsCode n ih decls nv nj k
  | decls, nv, nj, .call _ _ fn _ k => by
    have hK := growsCode n ih decls nv nj k
    rw [il_call]
    split
    · exact hK
    · next callee _ =>
      have hB := ih (decls.filter (·.name != fn))
        ((inlineCode (n+1) decls nv nj k).2.1 + 1 + callee.maxVar + 1)
        ((inlineCode (n+1) decls nv nj k).2.2 + 1 + callee.body.maxJp + 1)
        (shiftCode ((inlineCode (n+1) decls nv nj k).2.1 + 1) ((inlineCode (n+1) decls nv nj k).2.2 + 1)
          callee.body)
      simp only
      split <;> (simp only; omega)
  | decls, nv, nj, .cases _ alts d => by
    have hA := growsAlts n ih decls nv nj alts
    rw [il_cases]
    cases d with
    | none => simpa [ilOpt] using hA
    | some c =>
      have hD := growsCode n ih decls (ilAlts (n+1) decls nv nj alts).2.1
        (ilAlts (n+1) decls nv nj alts).2.2 c
      simp only [ilOpt]; omega
  | decls, nv, nj, .jp _ _ b k => by
    have h1 := growsCode n ih decls nv nj b
    have h2 := growsCode n ih decls (inlineCode (n+1) decls nv nj b).2.1 (inlineCode (n+1) decls nv nj b).2.2 k
    rw [il_jp]; simp only; omega
  | decls, nv, nj, .guard _ b k => by
    have h1 := growsCode n ih decls nv nj b
    have h2 := growsCode n ih decls (inlineCode (n+1) decls nv nj b).2.1 (inlineCode (n+1) decls nv nj b).2.2 k
    rw [il_guard]; simp only; omega
  | decls, nv, nj, .jmp .. => by rw [il_jmp]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | decls, nv, nj, .ret _ => by rw [il_ret]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | decls, nv, nj, .unreachable => by rw [il_unreachable]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
end

theorem grows : ∀ n, Grows n
  | 0 => fun _ _ _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | n + 1 => growsCode n (grows n)

end LeanNative.Proofs.Passes.InlOwn
