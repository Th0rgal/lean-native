import LeanNative.IR.LNIR0

/-!
# An injective token encoding of `LNIR0.Code` (`IngestEnc`)

`encCode` prints a term as a list of tokens. Every leaf (types, literals, primitive ops, guard
conditions, parameter and variable lists) is a single token of a decidable type. `encCode_inj`
proves that the encoding is injective and prefix-free. A token-level comparison therefore decides
*term equality* of `LNIR0.Code`, which has no `DecidableEq` of its own.
-/

namespace LeanNative.Proofs.Ingest

open LeanNative.IR LeanNative.IR.LNIR0

/-- Tokens: a nested sum of decidable leaf types. -/
abbrev Tok := Nat ⊕ String ⊕ LNIRType ⊕ Lit ⊕ PrimOp ⊕ GuardCond ⊕ List Param ⊕ List Nat ⊕ List (Nat × ScalarTy)

instance decEqSum {α β : Type} [DecidableEq α] [DecidableEq β] : DecidableEq (α ⊕ β)
  | .inl a, .inl b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Sum.inl.inj e))
  | .inr a, .inr b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Sum.inr.inj e))
  | .inl _, .inr _ => isFalse (fun e => by cases e)
  | .inr _, .inl _ => isFalse (fun e => by cases e)

instance : DecidableEq Tok := inferInstance

def tN (n : Nat) : Tok := .inl n
def tS (s : String) : Tok := .inr (.inl s)
def tT (t : LNIRType) : Tok := .inr (.inr (.inl t))
def tL (l : Lit) : Tok := .inr (.inr (.inr (.inl l)))
def tO (o : PrimOp) : Tok := .inr (.inr (.inr (.inr (.inl o))))
def tG (g : GuardCond) : Tok := .inr (.inr (.inr (.inr (.inr (.inl g)))))
def tP (ps : List Param) : Tok := .inr (.inr (.inr (.inr (.inr (.inr (.inl ps))))))
def tV (xs : List Nat) : Tok := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl xs)))))))
def tW (xs : List (Nat × ScalarTy)) : Tok := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr xs)))))))

mutual
def encCode : Code → List Tok
  | .letLit d ty l k => tN 0 :: tN d :: tT ty :: tL l :: encCode k
  | .letOp d ty op args k => tN 1 :: tN d :: tT ty :: tO op :: tV args :: encCode k
  | .alloc d tag objs scs k => tN 2 :: tN d :: tN tag :: tV objs :: tW scs :: encCode k
  | .reuse d slot tag objs scs k => tN 3 :: tN d :: tN slot :: tN tag :: tV objs :: tW scs :: encCode k
  | .rcInc s n k => tN 4 :: tN s :: tN n :: encCode k
  | .rcDec s n k => tN 5 :: tN s :: tN n :: encCode k
  | .call d ty f args k => tN 6 :: tN d :: tT ty :: tS f :: tV args :: encCode k
  | .cases s alts d => tN 7 :: tN s :: encAlts alts ++ encOpt d
  | .jp id ps b k => tN 8 :: tN id :: tP ps :: encCode b ++ encCode k
  | .jmp id args => [tN 9, tN id, tV args]
  | .guard g f r => tN 10 :: tG g :: encCode f ++ encCode r
  | .ret x => [tN 11, tN x]
  | .unreachable => [tN 12]

def encAlts : List (Alt Code) → List Tok
  | [] => [tN 0]
  | .ctorAlt t ob sb b :: r => tN 1 :: tN t :: tV ob :: tW sb :: encCode b ++ encAlts r
  | .litAlt l b :: r => tN 2 :: tL l :: encCode b ++ encAlts r

def encOpt : Option Code → List Tok
  | none => [tN 0]
  | some c => tN 1 :: encCode c
end

mutual
/-- **The encoding is injective and prefix-free.** -/
theorem encCode_inj : ∀ (c₁ c₂ : Code) (r₁ r₂ : List Tok),
    encCode c₁ ++ r₁ = encCode c₂ ++ r₂ → c₁ = c₂ ∧ r₁ = r₂
  | .letLit d ty l k, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN, tT, tL] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := encCode_inj k _ r₁ r₂ h; exact ⟨rfl, rfl⟩
  | .letOp d ty op args k, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN, tT, tO, tV] at h
    obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := encCode_inj k _ r₁ r₂ h; exact ⟨rfl, rfl⟩
  | .alloc d tag objs scs k, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN, tV, tW] at h
    obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := encCode_inj k _ r₁ r₂ h; exact ⟨rfl, rfl⟩
  | .reuse d slot tag objs scs k, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN, tV, tW] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := encCode_inj k _ r₁ r₂ h; exact ⟨rfl, rfl⟩
  | .rcInc s n k, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN] at h
    obtain ⟨rfl, rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := encCode_inj k _ r₁ r₂ h; exact ⟨rfl, rfl⟩
  | .rcDec s n k, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN] at h
    obtain ⟨rfl, rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := encCode_inj k _ r₁ r₂ h; exact ⟨rfl, rfl⟩
  | .call d ty f args k, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN, tT, tS, tV] at h
    obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := encCode_inj k _ r₁ r₂ h; exact ⟨rfl, rfl⟩
  | .cases s alts d, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN] at h
    rename_i s' alts' d'
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h2⟩ := encAlts_inj alts alts' _ _ (by simpa using h)
    obtain ⟨rfl, rfl⟩ := encOpt_inj d d' _ _ h2; exact ⟨rfl, rfl⟩
  | .jp id ps b k, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN, tP] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rename_i b' k'
    obtain ⟨rfl, h2⟩ := encCode_inj b b' _ _ (by simpa using h)
    obtain ⟨rfl, rfl⟩ := encCode_inj k k' _ _ h2; exact ⟨rfl, rfl⟩
  | .jmp id args, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN, tV] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | .guard g f r, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN, tG] at h
    obtain ⟨rfl, h⟩ := h
    rename_i f' r'
    obtain ⟨rfl, h2⟩ := encCode_inj f f' _ _ (by simpa using h)
    obtain ⟨rfl, rfl⟩ := encCode_inj r r' _ _ h2; exact ⟨rfl, rfl⟩
  | .ret x, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | .unreachable, c₂, r₁, r₂, h => by
    cases c₂ <;> simp [encCode, tN] at h
    exact ⟨rfl, h⟩

theorem encAlts_inj : ∀ (a₁ a₂ : List (Alt Code)) (r₁ r₂ : List Tok),
    encAlts a₁ ++ r₁ = encAlts a₂ ++ r₂ → a₁ = a₂ ∧ r₁ = r₂
  | [], a₂, r₁, r₂, h => by
    cases a₂ with
    | nil => simp [encAlts] at h; exact ⟨rfl, h⟩
    | cons x _ => cases x <;> simp [encAlts, tN] at h
  | .ctorAlt t ob sb b :: r, a₂, r₁, r₂, h => by
    cases a₂ with
    | nil => simp [encAlts, tN] at h
    | cons x r' =>
      cases x with
      | ctorAlt t' ob' sb' b' =>
        simp [encAlts, tN, tV, tW] at h
        obtain ⟨rfl, rfl, rfl, h⟩ := h
        obtain ⟨rfl, h2⟩ := encCode_inj b b' _ _ (by simpa using h)
        obtain ⟨rfl, rfl⟩ := encAlts_inj r r' _ _ h2; exact ⟨rfl, rfl⟩
      | litAlt => simp [encAlts, tN] at h
  | .litAlt l b :: r, a₂, r₁, r₂, h => by
    cases a₂ with
    | nil => simp [encAlts, tN] at h
    | cons x r' =>
      cases x with
      | litAlt l' b' =>
        simp [encAlts, tN, tL] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨rfl, h2⟩ := encCode_inj b b' _ _ (by simpa using h)
        obtain ⟨rfl, rfl⟩ := encAlts_inj r r' _ _ h2; exact ⟨rfl, rfl⟩
      | ctorAlt => simp [encAlts, tN] at h

theorem encOpt_inj : ∀ (o₁ o₂ : Option Code) (r₁ r₂ : List Tok),
    encOpt o₁ ++ r₁ = encOpt o₂ ++ r₂ → o₁ = o₂ ∧ r₁ = r₂
  | none, none, r₁, r₂, h => by simp [encOpt] at h; exact ⟨rfl, h⟩
  | none, some _, _, _, h => by simp [encOpt, tN] at h
  | some _, none, _, _, h => by simp [encOpt, tN] at h
  | some c, some c', r₁, r₂, h => by
    simp [encOpt] at h
    obtain ⟨rfl, rfl⟩ := encCode_inj c c' _ _ h; exact ⟨rfl, rfl⟩
end

theorem encCode_injective {c₁ c₂ : Code} (h : encCode c₁ = encCode c₂) : c₁ = c₂ :=
  (encCode_inj c₁ c₂ [] [] (by simpa using h)).1

end LeanNative.Proofs.Ingest
