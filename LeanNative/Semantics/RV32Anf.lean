set_option autoImplicit false

namespace LeanNative.RV32Anf

/-! ### Degree-2 GF(2) Algebraic Normal Form (ANF) -/

structure Anf where
  const : Bool
  lin : List Nat
  quad : List (Nat × Nat)
  deriving DecidableEq, Repr

def Anf.zero : Anf := ⟨false, [], []⟩
def Anf.one : Anf := ⟨true, [], []⟩
def Anf.ofBool (b : Bool) : Anf := ⟨b, [], []⟩
def Anf.var (v : Nat) : Anf := ⟨false, [v], []⟩
def Anf.isConst (a : Anf) : Bool := a.lin.isEmpty && a.quad.isEmpty

def evalLin (env : Nat → Bool) : List Nat → Bool
  | [] => false
  | v :: rest => Bool.xor (env v) (evalLin env rest)

def evalQuad (env : Nat → Bool) : List (Nat × Nat) → Bool
  | [] => false
  | (u, v) :: rest => Bool.xor (env u && env v) (evalQuad env rest)

def Anf.eval (env : Nat → Bool) (a : Anf) : Bool :=
  Bool.xor a.const (Bool.xor (evalLin env a.lin) (evalQuad env a.quad))

def toggleNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then ys else y :: toggleNat x ys

def pairLt (p q : Nat × Nat) : Bool := p.1 < q.1 || (p.1 == q.1 && p.2 < q.2)

def togglePair (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [p]
  | q :: qs => if pairLt p q then p :: q :: qs else if p == q then qs else q :: togglePair p qs

def xorNatList (xs ys : List Nat) : List Nat :=
  match ys with | [] => xs | _ => xs.foldl (fun acc x => toggleNat x acc) ys

def xorPairList (xs ys : List (Nat × Nat)) : List (Nat × Nat) :=
  match ys with | [] => xs | _ => xs.foldl (fun acc x => togglePair x acc) ys

def Anf.not (a : Anf) : Anf := { a with const := !a.const }

def Anf.xor (a b : Anf) : Anf :=
  ⟨Bool.xor a.const b.const, xorNatList a.lin b.lin, xorPairList a.quad b.quad⟩

def mkPair (u v : Nat) : Nat × Nat := if u < v then (u, v) else (v, u)

def mulLinOne (u : Nat) (bs : List Nat) (acc : List Nat × List (Nat × Nat)) :
    List Nat × List (Nat × Nat) :=
  bs.foldl (fun st v => if u == v then (toggleNat u st.1, st.2) else (st.1, togglePair (mkPair u v) st.2)) acc

def mulLin (as bs : List Nat) (acc : List Nat × List (Nat × Nat)) :
    List Nat × List (Nat × Nat) :=
  as.foldl (fun st u => mulLinOne u bs st) acc

def Anf.and? (a b : Anf) : Option Anf :=
  if a.isConst then some (if a.const then b else .zero)
  else if b.isConst then some (if b.const then a else .zero)
  else if a.quad.isEmpty && b.quad.isEmpty then
    let l0 := if b.const then a.lin else []
    let l1 := if a.const then xorNatList b.lin l0 else l0
    let (lin, quad) := mulLin a.lin b.lin (l1, [])
    some ⟨a.const && b.const, lin, quad⟩
  else none

def Anf.or? (a b : Anf) : Option Anf :=
  if a.isConst then some (if a.const then .one else b)
  else if b.isConst then some (if b.const then .one else a)
  else match a.and? b with
    | some ab => some ((a.xor b).xor ab)
    | none => none

private theorem nat_beq_true (a : Nat) : (a == a) = true := by
  exact Nat.beq_refl a

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hq : (a == b) with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hq))

private theorem pair_eq_of_beq {p q : Nat × Nat} (h : (p == q) = true) : p = q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  change (Nat.beq p1 q1 && Nat.beq p2 q2) = true at h
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]

private theorem evalLin_toggle (env : Nat → Bool) (x : Nat) (xs : List Nat) :
    evalLin env (toggleNat x xs) = Bool.xor (env x) (evalLin env xs) := by
  induction xs with
  | nil => simp [toggleNat, evalLin]
  | cons y ys ih =>
    unfold toggleNat; by_cases hlt : x < y
    · simp only [hlt, ite_true, evalLin]
    · by_cases heq : x = y
      · subst heq; simp only [hlt, ite_false, nat_beq_true, ite_true, evalLin]
        cases env x <;> cases evalLin env ys <;> rfl
      · have hbeq : (x == y) = false := nat_beq_false heq
        simp only [hlt, ite_false, hbeq, Bool.false_eq_true, evalLin, ih]
        cases env x <;> cases env y <;> cases evalLin env ys <;> rfl

private theorem evalQuad_toggle (env : Nat → Bool) (p : Nat × Nat) (qs : List (Nat × Nat)) :
    evalQuad env (togglePair p qs) = Bool.xor (env p.1 && env p.2) (evalQuad env qs) := by
  induction qs with
  | nil => simp [togglePair, evalQuad]
  | cons q qs ih =>
    unfold togglePair; cases hlt : pairLt p q with
    | true => simp only [ite_true, evalQuad]
    | false =>
      cases heq : (p == q) with
      | true =>
        have hpq : p = q := pair_eq_of_beq heq; subst hpq
        simp only [Bool.false_eq_true, ite_false, ite_true, evalQuad]
        cases env p.1 <;> cases env p.2 <;> cases evalQuad env qs <;> rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false, evalQuad, ih]
        cases env p.1 <;> cases env p.2 <;> cases env q.1 <;> cases env q.2 <;>
          cases evalQuad env qs <;> rfl

private theorem evalLin_foldl_toggle (env : Nat → Bool) (xs ys : List Nat) :
    evalLin env (xs.foldl (fun acc x => toggleNat x acc) ys) = Bool.xor (evalLin env xs) (evalLin env ys) := by
  induction xs generalizing ys with
  | nil => simp [evalLin]
  | cons x xs ih =>
    simp only [List.foldl_cons, evalLin, ih, evalLin_toggle]
    cases env x <;> cases evalLin env xs <;> cases evalLin env ys <;> rfl

private theorem evalQuad_foldl_toggle (env : Nat → Bool) (xs ys : List (Nat × Nat)) :
    evalQuad env (xs.foldl (fun acc x => togglePair x acc) ys) = Bool.xor (evalQuad env xs) (evalQuad env ys) := by
  induction xs generalizing ys with
  | nil => simp [evalQuad]
  | cons x xs ih =>
    simp only [List.foldl_cons, evalQuad, ih, evalQuad_toggle]
    cases env x.1 <;> cases env x.2 <;> cases evalQuad env xs <;> cases evalQuad env ys <;> rfl

private theorem evalLin_xorList (env : Nat → Bool) (xs ys : List Nat) :
    evalLin env (xorNatList xs ys) = Bool.xor (evalLin env xs) (evalLin env ys) := by
  unfold xorNatList; cases ys with | nil => simp [evalLin] | cons y ys => exact evalLin_foldl_toggle env xs (y :: ys)

private theorem evalQuad_xorList (env : Nat → Bool) (xs ys : List (Nat × Nat)) :
    evalQuad env (xorPairList xs ys) = Bool.xor (evalQuad env xs) (evalQuad env ys) := by
  unfold xorPairList; cases ys with | nil => simp [evalQuad] | cons y ys => exact evalQuad_foldl_toggle env xs (y :: ys)

theorem Anf.eval_zero (env : Nat → Bool) : Anf.zero.eval env = false := rfl
theorem Anf.eval_one (env : Nat → Bool) : Anf.one.eval env = true := rfl
theorem Anf.eval_ofBool (env : Nat → Bool) (b : Bool) : (Anf.ofBool b).eval env = b := by cases b <;> rfl
theorem Anf.eval_var (env : Nat → Bool) (v : Nat) : (Anf.var v).eval env = env v := by
  simp [Anf.eval, Anf.var, evalLin, evalQuad]

theorem Anf.eval_isConst (env : Nat → Bool) (a : Anf) (h : a.isConst = true) :
    a.eval env = a.const := by
  have ⟨hl, hq⟩ := Bool.and_eq_true_iff.mp h
  cases hal : a.lin <;> simp [hal] at hl; cases haq : a.quad <;> simp [haq] at hq
  simp [Anf.eval, hal, haq, evalLin, evalQuad]

theorem Anf.eval_not (env : Nat → Bool) (a : Anf) : a.not.eval env = !(a.eval env) := by
  simp only [Anf.not, Anf.eval]
  cases a.const <;> cases evalLin env a.lin <;> cases evalQuad env a.quad <;> rfl

theorem Anf.eval_xor (env : Nat → Bool) (a b : Anf) :
    (a.xor b).eval env = Bool.xor (a.eval env) (b.eval env) := by
  simp only [Anf.xor, Anf.eval, evalLin_xorList, evalQuad_xorList]
  cases a.const <;> cases b.const <;> cases evalLin env a.lin <;> cases evalLin env b.lin <;>
    cases evalQuad env a.quad <;> cases evalQuad env b.quad <;> rfl

private theorem eval_mulLinOne (env : Nat → Bool) (u : Nat) (bs : List Nat) (acc : List Nat × List (Nat × Nat)) :
    let res := mulLinOne u bs acc
    Bool.xor (evalLin env res.1) (evalQuad env res.2) =
      Bool.xor (env u && evalLin env bs) (Bool.xor (evalLin env acc.1) (evalQuad env acc.2)) := by
  induction bs generalizing acc with
  | nil => simp only [mulLinOne, List.foldl_nil, evalLin, Bool.and_false, Bool.false_xor]
  | cons v bs ih =>
    simp only [mulLinOne, List.foldl_cons, evalLin] at ih ⊢; rw [ih]
    by_cases huv : u = v
    · subst huv; simp only [nat_beq_true, ite_true, evalLin_toggle]
      cases env u <;> cases evalLin env bs <;> cases evalLin env acc.1 <;> cases evalQuad env acc.2 <;> rfl
    · have hbeq : (u == v) = false := nat_beq_false huv
      have hpair : (env (mkPair u v).1 && env (mkPair u v).2) = (env u && env v) := by
        unfold mkPair; by_cases hlt : u < v
        · simp only [hlt, ite_true]
        · simp only [hlt, ite_false]; cases env u <;> cases env v <;> rfl
      simp only [hbeq, Bool.false_eq_true, ite_false, evalQuad_toggle, hpair]
      cases env u <;> cases env v <;> cases evalLin env bs <;>
        cases evalLin env acc.1 <;> cases evalQuad env acc.2 <;> rfl

private theorem eval_mulLin (env : Nat → Bool) (as bs : List Nat) (acc : List Nat × List (Nat × Nat)) :
    let res := mulLin as bs acc
    Bool.xor (evalLin env res.1) (evalQuad env res.2) =
      Bool.xor (evalLin env as && evalLin env bs) (Bool.xor (evalLin env acc.1) (evalQuad env acc.2)) := by
  induction as generalizing acc with
  | nil => simp [mulLin, evalLin]
  | cons u as ih =>
    simp only [mulLin, List.foldl_cons, evalLin] at ih ⊢; rw [ih, eval_mulLinOne]
    cases env u <;> cases evalLin env as <;> cases evalLin env bs <;>
      cases evalLin env acc.1 <;> cases evalQuad env acc.2 <;> rfl

theorem Anf.eval_and? (env : Nat → Bool) {a b c : Anf} (h : a.and? b = some c) :
    c.eval env = (a.eval env && b.eval env) := by
  unfold Anf.and? at h
  cases ha : a.isConst with
  | true => simp [ha] at h; subst h; rw [Anf.eval_isConst env a ha]; cases a.const <;> simp [Anf.eval_zero]
  | false =>
    cases hb : b.isConst with
    | true => simp [ha, hb] at h; subst h; rw [Anf.eval_isConst env b hb]; cases b.const <;> simp [Anf.eval_zero]
    | false =>
      cases hq : (a.quad.isEmpty && b.quad.isEmpty) with
      | false => simp [ha, hb, hq] at h
      | true =>
        simp [ha, hb, hq] at h; subst h
        have ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
        cases haq : a.quad <;> simp [haq] at hqa; cases hbq : b.quad <;> simp [hbq] at hqb
        have hm := eval_mulLin env a.lin b.lin
          (if a.const then xorNatList b.lin (if b.const then a.lin else []) else (if b.const then a.lin else []), [])
        simp only [evalQuad, Bool.xor_false] at hm
        simp only [Anf.eval, haq, hbq, evalQuad, Bool.xor_false]; rw [hm]
        cases a.const <;> cases b.const <;> simp [evalLin_xorList, evalLin] <;>
          cases evalLin env a.lin <;> cases evalLin env b.lin <;> rfl

theorem Anf.eval_or? (env : Nat → Bool) {a b c : Anf} (h : a.or? b = some c) :
    c.eval env = (a.eval env || b.eval env) := by
  unfold Anf.or? at h
  cases ha : a.isConst with
  | true => simp [ha] at h; subst h; rw [Anf.eval_isConst env a ha]; cases a.const <;> simp [Anf.eval_one]
  | false =>
    cases hb : b.isConst with
    | true => simp [ha, hb] at h; subst h; rw [Anf.eval_isConst env b hb]; cases b.const <;> simp [Anf.eval_one]
    | false =>
      cases hab : a.and? b with
      | none => simp [ha, hb, hab] at h
      | some ab =>
        simp [ha, hb, hab] at h; subst h
        rw [Anf.eval_xor, Anf.eval_xor, Anf.eval_and? env hab]
        cases a.eval env <;> cases b.eval env <;> rfl

end LeanNative.RV32Anf
