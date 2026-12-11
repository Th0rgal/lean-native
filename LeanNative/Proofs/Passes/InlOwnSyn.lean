import LeanNative.Proofs.Passes.InlineShift

/-!
# Syntactic facts for the inlining simulation (`LeanNative.Proofs.Passes.InlOwnSyn`)

Pure rewriting lemmas about `InlineCases` used by the ownership-based inlining simulation:

* `shift_zero`: `shiftCode 0 0` is the identity;
* `rrwj_idem`: redirecting returns twice only keeps the inner redirection;
* `modeCode`: the three ways an inlined body is closed off (plain `ret`, returns redirected to a
  join point, or the single return spliced into a continuation), with its composition laws;
* `ic`, the shifted-then-inlined code, its per-constructor equations, and counter monotonicity.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.InlineCases

/-! ## `shiftCode 0 0` -/

theorem rename_zero : ∀ g : GuardCond, g.renameVars (· + 0) = g
  | .conj g1 g2 => by simp only [GuardCond.renameVars, rename_zero g1, rename_zero g2]
  | .constBool _ | .varTrue _ | .wordEq .. | .wordUlt .. | .nonZero .. | .hasTag .. | .isUniqueObj _
  | .ptrDisjoint .. => by simp [GuardCond.renameVars]

mutual
theorem shiftAltList_zero : ∀ alts : List (Alt Code), shiftAltList 0 0 alts = alts
  | [] => rfl
  | .ctorAlt t ob sb b :: r => by
    have hob : ob.map (· + 0) = ob := by simp
    have hsb : (sb.map fun (v, s) => (v + 0, s)) = sb := by simp
    simp only [shiftAltList, shiftAlt, hob, hsb, shift_zero b, shiftAltList_zero r]
  | .litAlt l b :: r => by simp only [shiftAltList, shiftAlt, shift_zero b, shiftAltList_zero r]

theorem shift_zero : ∀ c : Code, shiftCode 0 0 c = c
  | .letLit d t l k => by simp only [shiftCode, shift_zero k, Nat.add_zero]
  | .letOp d t op as k => by simp only [shiftCode, shift_zero k, Nat.add_zero, List.map_id']
  | .alloc d t os ss k => by simp [shiftCode, shift_zero k]
  | .reuse d s t os ss k => by simp [shiftCode, shift_zero k]
  | .rcInc s n k => by simp only [shiftCode, shift_zero k, Nat.add_zero]
  | .rcDec s n k => by simp only [shiftCode, shift_zero k, Nat.add_zero]
  | .call d t f as k => by simp only [shiftCode, shift_zero k, Nat.add_zero, List.map_id']
  | .cases s alts d => by
    cases d with
    | none => simp only [shiftCode, shiftOpt, shiftAltList_zero alts, Nat.add_zero]
    | some c => simp only [shiftCode, shiftOpt, shiftAltList_zero alts, shift_zero c, Nat.add_zero]
  | .jp i ps b k => by simp [shiftCode, shift_zero b, shift_zero k]
  | .jmp i as => by simp [shiftCode]
  | .guard g f r => by
    simp only [shiftCode, shift_zero f, shift_zero r, rename_zero g]
  | .ret s => by simp [shiftCode]
  | .unreachable => rfl
end

/-! ## Return redirection -/

mutual
theorem rrwjAltList_idem (r r' : JoinPointId) : ∀ alts : List (Alt Code),
    retToJmpAltList r (retToJmpAltList r' alts) = retToJmpAltList r' alts
  | [] => rfl
  | .ctorAlt t ob sb b :: rest => by
    simp only [retToJmpAltList, retToJmpAlt, rrwj_idem r r' b, rrwjAltList_idem r r' rest]
  | .litAlt l b :: rest => by
    simp only [retToJmpAltList, retToJmpAlt, rrwj_idem r r' b, rrwjAltList_idem r r' rest]

theorem rrwj_idem (r r' : JoinPointId) : ∀ c : Code,
    replaceRetWithJmp r (replaceRetWithJmp r' c) = replaceRetWithJmp r' c
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k
  | .rcDec _ _ k | .call _ _ _ _ k => by simp only [replaceRetWithJmp, rrwj_idem r r' k]
  | .cases s alts d => by
    cases d with
    | none => simp only [replaceRetWithJmp, retToJmpOpt, rrwjAltList_idem r r' alts]
    | some c => simp only [replaceRetWithJmp, retToJmpOpt, rrwjAltList_idem r r' alts, rrwj_idem r r' c]
  | .jp _ _ b k | .guard _ b k => by simp only [replaceRetWithJmp, rrwj_idem r r' b, rrwj_idem r r' k]
  | .jmp .. | .ret _ | .unreachable => rfl
end

theorem rrwj_bindCopies (r : JoinPointId) : ∀ (cs : List (VarId × LNIRType × VarId)) (X : Code),
    replaceRetWithJmp r (bindCopies cs X) = bindCopies cs (replaceRetWithJmp r X)
  | [], _ => rfl
  | _ :: cs, X => by simp only [bindCopies, replaceRetWithJmp, rrwj_bindCopies r cs X]

/-! ## Splicing the single return -/

theorem splice_bindCopies (D : VarId) (T : LNIRType) (C : Code) :
    ∀ (cs : List (VarId × LNIRType × VarId)) (X : Code),
      spliceSingleRet? D T C (bindCopies cs X) = (spliceSingleRet? D T C X).map (bindCopies cs)
  | [], X => by simp [bindCopies]
  | (d, t, s) :: cs, X => by
    simp only [bindCopies, spliceSingleRet?, splice_bindCopies D T C cs X, Option.map_map]; rfl

theorem splice_splice {D : VarId} {T : LNIRType} {C : Code} {d : VarId} {t : LNIRType} {k : Code} :
    ∀ {X Y : Code}, spliceSingleRet? d t k X = some Y →
      spliceSingleRet? D T C Y = (spliceSingleRet? D T C k).bind (fun k'' => spliceSingleRet? d t k'' X)
  | .ret r, Y, h => by
    simp only [spliceSingleRet?, Option.some.injEq] at h; subst h
    simp only [spliceSingleRet?]
    cases spliceSingleRet? D T C k <;> rfl
  | .letLit _ _ _ X, Y, h | .letOp _ _ _ _ X, Y, h | .alloc _ _ _ _ X, Y, h
  | .reuse _ _ _ _ _ X, Y, h | .rcInc _ _ X, Y, h | .rcDec _ _ X, Y, h | .call _ _ _ _ X, Y, h => by
    simp only [spliceSingleRet?, Option.map_eq_some_iff] at h
    obtain ⟨Y', hY', rfl⟩ := h
    simp only [spliceSingleRet?, splice_splice hY']
    cases spliceSingleRet? D T C k <;> simp
  | .cases .., _, h | .jp .., _, h | .jmp .., _, h | .guard .., _, h | .unreachable, _, h => by
    simp [spliceSingleRet?] at h

theorem splice_rrwj (r : JoinPointId) {d : VarId} {t : LNIRType} {k : Code} :
    ∀ {X Y : Code}, spliceSingleRet? d t k X = some Y →
      spliceSingleRet? d t (replaceRetWithJmp r k) X = some (replaceRetWithJmp r Y)
  | .ret _, Y, h => by
    simp only [spliceSingleRet?, Option.some.injEq] at h ⊢; subst h; rfl
  | .letLit _ _ _ X, Y, h | .letOp _ _ _ _ X, Y, h | .alloc _ _ _ _ X, Y, h
  | .reuse _ _ _ _ _ X, Y, h | .rcInc _ _ X, Y, h | .rcDec _ _ X, Y, h | .call _ _ _ _ X, Y, h => by
    simp only [spliceSingleRet?, Option.map_eq_some_iff] at h
    obtain ⟨Y', hY', rfl⟩ := h
    simp [spliceSingleRet?, splice_rrwj r hY', replaceRetWithJmp]
  | .cases .., _, h | .jp .., _, h | .jmp .., _, h | .guard .., _, h | .unreachable, _, h => by
    simp [spliceSingleRet?] at h

/-! ## Closing modes -/

/-- How an inlined body is closed off: unchanged (`none`), every `ret r` redirected to
    `jmp j [r]` (`inl j`), or the single return spliced into `k` as `dst := copy r` (`inr`). -/
abbrev Mode := Option (JoinPointId ⊕ (VarId × LNIRType × Code))

def modeCode : Mode → Code → Option Code
  | none, c => some c
  | some (.inl j), c => some (replaceRetWithJmp j c)
  | some (.inr (d, t, k)), c => spliceSingleRet? d t k c

/-- Closing an inlined call site whose callee was spliced. -/
theorem modeCode_splice (M : Mode) {d : VarId} {t : LNIRType} {k X Y : Code}
    (cs : List (VarId × LNIRType × VarId)) (h : spliceSingleRet? d t k X = some Y) :
    modeCode M (bindCopies cs Y) =
      (modeCode M k).bind (fun k'' => (spliceSingleRet? d t k'' X).map (bindCopies cs)) := by
  match M with
  | none => simp [modeCode, h]
  | some (.inl j) => simp [modeCode, rrwj_bindCopies, splice_rrwj j h]
  | some (.inr (D, T, C)) =>
    simp only [modeCode, splice_bindCopies, splice_splice h]
    cases spliceSingleRet? D T C k <;> rfl

/-- Closing an inlined call site whose callee returns through the join point `j'`. -/
theorem modeCode_jp {M : Mode} {j j' : JoinPointId} {ps : List Param} {k Z c' : Code}
    {cs : List (VarId × LNIRType × VarId)}
    (h : modeCode M (.jp j ps k (bindCopies cs (replaceRetWithJmp j' Z))) = some c') :
    (∀ x, M ≠ some (.inr x)) ∧ ∃ k'', modeCode M k = some k'' ∧
      c' = .jp j ps k'' (bindCopies cs (replaceRetWithJmp j' Z)) := by
  match M with
  | none => simp only [modeCode, Option.some.injEq] at h; exact ⟨by simp, k, rfl, h.symm⟩
  | some (.inl r) =>
    simp only [modeCode, Option.some.injEq, replaceRetWithJmp, rrwj_bindCopies, rrwj_idem] at h
    exact ⟨by simp, _, rfl, h.symm⟩
  | some (.inr (D, T, C)) => simp [modeCode, spliceSingleRet?] at h

end LeanNative.Proofs.Passes.InlOwn
