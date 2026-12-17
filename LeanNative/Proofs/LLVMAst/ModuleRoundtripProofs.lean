import LeanNative.Backend.LLVMAst.Syntax
import LeanNative.Backend.LLVMAst.PP
import LeanNative.Backend.LLVMAst.Parse
import LeanNative.Proofs.LLVMAst.RoundtripProofs
import LeanNative.Proofs.LLVMAst.ParseTypeFuelMono

set_option linter.unusedSimpArgs false

/-!
# Module-Level Pretty-Printer Roundtrip Proof (`ppModule_roundtrip`, Spec Card L4-2)

Proves `∀ (m : LLVMModule), WellFormed m → parseModule (PP.ppModule m) = some m`
in pure Lean 4 (`0 sorryAx`, `0 native_decide`, `0` axioms beyond standard Lean axioms).
-/

namespace LeanNative.Backend.LLVMAst

open LeanNative.Backend.TargetIR

/-- Rest stream does not start with an identifier character. -/
def NotIdentHead : List Char → Prop
  | [] => True
  | c :: _ => isIdentChar c = false

/-- Rest stream does not start with a decimal digit. -/
def NotDigitHead : List Char → Prop
  | [] => True
  | c :: _ => isDigitChar c = false

/-- Rest stream does not start with `','`. -/
def NotCommaHead : List Char → Prop
  | [] => True
  | c :: _ => c ≠ ','

/-! ### String-literal `toList` normalization helpers -/

private theorem str_append_toList (a b : String) : (a ++ b).toList = a.toList ++ b.toList := by
  simp [String.toList_append]

private theorem tl_sp : " ".toList = [' '] := rfl
private theorem tl_sp2 : "  ".toList = [' ', ' '] := rfl
private theorem tl_sp4 : "    ".toList = [' ', ' ', ' ', ' '] := rfl
private theorem tl_comma : ", ".toList = [',', ' '] := rfl
private theorem tl_pct : "%".toList = ['%'] := rfl
private theorem tl_at : "@".toList = ['@'] := rfl
private theorem tl_eq : " = ".toList = [' ', '=', ' '] := rfl
private theorem tl_to : " to ".toList = [' ', 't', 'o', ' '] := rfl
private theorem tl_nl : "\n".toList = ['\n'] := rfl
private theorem tl_lp : "(".toList = ['('] := rfl
private theorem tl_rp : ")".toList = [')'] := rfl
private theorem tl_spAt : " @".toList = [' ', '@'] := rfl
private theorem tl_spPct : " %".toList = [' ', '%'] := rfl
private theorem tl_colonNl : ":\n".toList = [':', '\n'] := rfl
private theorem tl_openBr : " {\n".toList = [' ', '{', '\n'] := rfl
private theorem tl_rpOpenBr : ") {\n".toList = [')', ' ', '{', '\n'] := rfl
private theorem tl_closeBr : "\n}".toList = ['\n', '}'] := rfl
private theorem tl_lblPct : ", label %".toList = [',', ' ', 'l', 'a', 'b', 'e', 'l', ' ', '%'] := rfl
private theorem tl_swOpen : " [\n".toList = [' ', '[', '\n'] := rfl
private theorem tl_swClose : "\n  ]".toList = ['\n', ' ', ' ', ']'] := rfl
private theorem tl_phiOpen : "[ ".toList = ['[', ' '] := rfl
private theorem tl_phiMid : ", %".toList = [',', ' ', '%'] := rfl
private theorem tl_phiClose : " ]".toList = [' ', ']'] := rfl
private theorem tl_i32Sp : "i32 ".toList = ['i', '3', '2', ' '] := rfl
private theorem tl_align : ", align ".toList = [',', ' ', 'a', 'l', 'i', 'g', 'n', ' '] := rfl
private theorem tl_empty : "".toList = [] := rfl
private theorem tl_0x : "0x".toList = ['0', 'x'] := rfl
private theorem tl_alloca : "alloca ".toList = ['a', 'l', 'l', 'o', 'c', 'a', ' '] := rfl
private theorem tl_load : "load".toList = ['l', 'o', 'a', 'd'] := rfl
private theorem tl_store : "store".toList = ['s', 't', 'o', 'r', 'e'] := rfl
private theorem tl_icmp : "icmp ".toList = ['i', 'c', 'm', 'p', ' '] := rfl
private theorem tl_fcmp : "fcmp ".toList = ['f', 'c', 'm', 'p', ' '] := rfl
private theorem tl_bitcast : "bitcast ".toList = ['b', 'i', 't', 'c', 'a', 's', 't', ' '] := rfl
private theorem tl_inttoptr : "inttoptr ".toList = ['i', 'n', 't', 't', 'o', 'p', 't', 'r', ' '] := rfl
private theorem tl_ptrtoint : "ptrtoint ".toList = ['p', 't', 'r', 't', 'o', 'i', 'n', 't', ' '] := rfl
private theorem tl_gep : "getelementptr".toList = ['g', 'e', 't', 'e', 'l', 'e', 'm', 'e', 'n', 't', 'p', 't', 'r'] := rfl
private theorem tl_select : "select i1 ".toList = ['s', 'e', 'l', 'e', 'c', 't', ' ', 'i', '1', ' '] := rfl
private theorem tl_call : "call ".toList = ['c', 'a', 'l', 'l', ' '] := rfl
private theorem tl_atomicrmw : "atomicrmw ".toList = ['a', 't', 'o', 'm', 'i', 'c', 'r', 'm', 'w', ' '] := rfl
private theorem tl_insElem : "insertelement ".toList = ['i', 'n', 's', 'e', 'r', 't', 'e', 'l', 'e', 'm', 'e', 'n', 't', ' '] := rfl
private theorem tl_extElem : "extractelement ".toList = ['e', 'x', 't', 'r', 'a', 'c', 't', 'e', 'l', 'e', 'm', 'e', 'n', 't', ' '] := rfl
private theorem tl_shuf : "shufflevector ".toList = ['s', 'h', 'u', 'f', 'f', 'l', 'e', 'v', 'e', 'c', 't', 'o', 'r', ' '] := rfl
private theorem tl_shufMid : ", <".toList = [',', ' ', '<'] := rfl
private theorem tl_shufMid2 : " x i32> <".toList = [' ', 'x', ' ', 'i', '3', '2', '>', ' ', '<'] := rfl
private theorem tl_gt : ">".toList = ['>'] := rfl
private theorem tl_insVal : "insertvalue ".toList = ['i', 'n', 's', 'e', 'r', 't', 'v', 'a', 'l', 'u', 'e', ' '] := rfl
private theorem tl_extVal : "extractvalue ".toList = ['e', 'x', 't', 'r', 'a', 'c', 't', 'v', 'a', 'l', 'u', 'e', ' '] := rfl
private theorem tl_eqPhi : " = phi ".toList = [' ', '=', ' ', 'p', 'h', 'i', ' '] := rfl
private theorem tl_brLbl : "br label %".toList = ['b', 'r', ' ', 'l', 'a', 'b', 'e', 'l', ' ', '%'] := rfl
private theorem tl_brI1 : "br i1 ".toList = ['b', 'r', ' ', 'i', '1', ' '] := rfl
private theorem tl_switch : "switch ".toList = ['s', 'w', 'i', 't', 'c', 'h', ' '] := rfl
private theorem tl_retSp : "ret ".toList = ['r', 'e', 't', ' '] := rfl
private theorem tl_define : "define ".toList = ['d', 'e', 'f', 'i', 'n', 'e', ' '] := rfl
private theorem tl_declare : "declare ".toList = ['d', 'e', 'c', 'l', 'a', 'r', 'e', ' '] := rfl
private theorem tl_extSp : "external ".toList = ['e', 'x', 't', 'e', 'r', 'n', 'a', 'l', ' '] := rfl
private theorem tl_privSp : "private ".toList = ['p', 'r', 'i', 'v', 'a', 't', 'e', ' '] := rfl
private theorem tl_intSp : "internal ".toList = ['i', 'n', 't', 'e', 'r', 'n', 'a', 'l', ' '] := rfl
private theorem tl_weakSp : "weak_odr ".toList = ['w', 'e', 'a', 'k', '_', 'o', 'd', 'r', ' '] := rfl
private theorem tl_constSp : "constant ".toList = ['c', 'o', 'n', 's', 't', 'a', 'n', 't', ' '] := rfl
private theorem tl_globSp : "global ".toList = ['g', 'l', 'o', 'b', 'a', 'l', ' '] := rfl
private theorem tl_ptrtointSp : " = ptrtoint ".toList = [' ', '=', ' ', 'p', 't', 'r', 't', 'o', 'i', 'n', 't', ' '] := rfl
private theorem tl_spZeroext : " zeroext".toList = [' ','z','e','r','o','e','x','t'] := rfl
private theorem tl_spSignext : " signext".toList = [' ','s','i','g','n','e','x','t'] := rfl
private theorem tl_zeroextSp : "zeroext ".toList = ['z','e','r','o','e','x','t',' '] := rfl
private theorem tl_signextSp : "signext ".toList = ['s','i','g','n','e','x','t',' '] := rfl

private theorem str_join_append (a : String) (xs : List String) :
    List.foldl (· ++ ·) a xs = a ++ String.join xs := by
  induction xs generalizing a with
  | nil => simp [String.join]
  | cons x xs ih =>
    simp only [List.foldl_cons, String.join, String.empty_append]
    rw [ih (a ++ x), ih x, String.append_assoc]

private theorem str_join_cons (x : String) (xs : List String) :
    String.join (x :: xs) = x ++ String.join xs := by
  simp only [String.join, List.foldl_cons, String.empty_append]
  exact str_join_append x xs

private theorem str_intercalate_go_eq (sep a : String) (xs : List String) :
    sep.intercalate (a :: xs) = a ++ String.join (xs.map (sep ++ ·)) := by
  induction xs generalizing a with
  | nil =>
    change a = a ++ ""
    simp
  | cons y ys ih =>
    have hstep : sep.intercalate (a :: y :: ys) = sep.intercalate ((a ++ sep ++ y) :: ys) := rfl
    rw [hstep, ih (a ++ sep ++ y), List.map_cons, str_join_cons]; simp only [String.append_assoc]

private theorem str_intercalate_cons (sep x : String) (xs : List String) :
    String.intercalate sep (x :: xs) =
      match xs with
      | [] => x
      | _ :: _ => x ++ sep ++ String.intercalate sep xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    rw [str_intercalate_go_eq, str_intercalate_go_eq, List.map_cons, str_join_cons]
    simp only [String.append_assoc]

private theorem str_intercalate_cons2 (sep x y : String) (ys : List String) :
    String.intercalate sep (x :: y :: ys) = x ++ sep ++ String.intercalate sep (y :: ys) :=
  str_intercalate_cons sep x (y :: ys)

private theorem intercalate_nl_lines (xs : List String) (last : String) :
    String.intercalate "\n" (xs ++ [last]) =
      String.join (xs.map (· ++ "\n")) ++ last := by
  induction xs with
  | nil =>
    change last = "" ++ last
    simp
  | cons x xs ih =>
    simp only [List.cons_append, str_intercalate_cons, List.map_cons, str_join_cons]
    cases xs with
    | nil =>
      change x ++ "\n" ++ last = x ++ "\n" ++ "" ++ last
      simp [String.append_assoc]
    | cons y ys =>
      simp only [List.cons_append] at ih ⊢
      rw [ih]; simp only [String.append_assoc]

private theorem intercalate_nl_cons_tail (h : String) (ts : List String) :
    String.intercalate "\n" (h :: ts) = h ++ String.join (ts.map ("\n" ++ ·)) :=
  str_intercalate_go_eq "\n" h ts

private theorem join_nl_append (l1 l2 : List String) :
    String.join ((l1 ++ l2).map ("\n" ++ ·)) =
      String.join (l1.map ("\n" ++ ·)) ++ String.join (l2.map ("\n" ++ ·)) := by
  induction l1 with
  | nil => simp [String.join]
  | cons x xs ih =>
    simp only [List.cons_append, List.map_cons, str_join_cons]
    rw [ih]; simp only [String.append_assoc]

/-! ### Primitive parser inversion lemmas -/

private theorem parseLit_append (pfx rest : List Char) :
    Parse.parseLit pfx (pfx ++ rest) = some rest := by
  induction pfx with
  | nil => rfl
  | cons p ps ih => simp [Parse.parseLit, ih]

private theorem readWhileIdent_append (xs rest : List Char)
    (hxs : ∀ c ∈ xs, isIdentChar c = true) (hrest : NotIdentHead rest) :
    Parse.readWhileIdent (xs ++ rest) = (xs, rest) := by
  induction xs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp only [List.nil_append, Parse.readWhileIdent]
      simp [NotIdentHead] at hrest
      simp [hrest]
  | cons c cs ih =>
    have hc : isIdentChar c = true := hxs c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, isIdentChar x = true := fun x hx => hxs x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, Parse.readWhileIdent, hc, ↓reduceIte, ih hcs]

private theorem parseIdent_append (s : String) (rest : List Char)
    (hs : ValidIdent s) (hrest : NotIdentHead rest) :
    Parse.parseIdent (s.toList ++ rest) = some (s, rest) := by
  rcases hs with ⟨hne, hall⟩
  unfold Parse.parseIdent
  rw [readWhileIdent_append s.toList rest hall hrest]
  cases hcs : s.toList with
  | nil => exact absurd hcs hne
  | cons c cs =>
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    rw [← hcs]
    exact String.ofList_toList

private theorem readUntilQuoteOrNL_append (xs rest : List Char)
    (hxs : ∀ c ∈ xs, c ≠ '"' ∧ c ≠ '\n')
    (hhead : ∀ c cs, rest = c :: cs → c = '"' ∨ c = '\n') :
    Parse.readUntilQuoteOrNL (xs ++ rest) = (xs, rest) := by
  induction xs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp only [List.nil_append, Parse.readUntilQuoteOrNL]
      rcases hhead c cs rfl with rfl | rfl <;> rfl
  | cons c cs ih =>
    have hc := hxs c (List.mem_cons_self ..)
    have hne : (c == '"' || c == '\n') = false := by simp [hc.1, hc.2]
    have hcs : ∀ x ∈ cs, x ≠ '"' ∧ x ≠ '\n' := fun x hx => hxs x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, Parse.readUntilQuoteOrNL, hne, Bool.false_eq_true, ↓reduceIte, ih hcs]

private theorem parseHeaderStr_append (s : String) (rest : List Char)
    (hs : ValidHeaderStr s) :
    Parse.parseHeaderStr (s.toList ++ '"' :: rest) = some (s, rest) := by
  unfold Parse.parseHeaderStr
  rw [readUntilQuoteOrNL_append s.toList ('"' :: rest) hs (fun _ _ h => by injection h with hc; exact Or.inl hc.symm)]
  simp [String.ofList_toList]

private theorem natDigits_nonempty_digit (n : Nat) :
    ∃ c cs, isDigitChar c = true ∧ TargetIR.natDigits n = c :: cs := by
  unfold TargetIR.natDigits
  have haux : ∀ fuel m acc, 0 < fuel →
      ∃ c cs, (c = TargetIR.digitChar (m % 10) ∨ ∃ k < 10, c = TargetIR.digitChar k) ∧
        TargetIR.natDigitsAux fuel m acc = c :: cs := by
    intro fuel
    induction fuel with
    | zero => intro _ _ h; omega
    | succ f ih =>
      intro m acc _
      simp only [TargetIR.natDigitsAux]
      by_cases hlt : m < 10
      · simp only [hlt, ↓reduceIte]; exact ⟨_, _, Or.inl rfl, rfl⟩
      · simp only [hlt, ↓reduceIte]
        cases f with
        | zero => exact ⟨_, _, Or.inl rfl, rfl⟩
        | succ f' =>
          rcases ih (m / 10) (TargetIR.digitChar (m % 10) :: acc) (by omega) with ⟨c, cs, hd, heq⟩
          refine ⟨c, cs, ?_, heq⟩
          rcases hd with rfl | ⟨k, hk, rfl⟩
          · exact Or.inr ⟨(m / 10) % 10, Nat.mod_lt _ (by decide), rfl⟩
          · exact Or.inr ⟨k, hk, rfl⟩
  rcases haux (n + 1) n [] (by omega) with ⟨c, cs, hd, heq⟩
  refine ⟨c, cs, ?_, heq⟩
  have hdig : ∀ k < 10, isDigitChar (TargetIR.digitChar k) = true := by
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
    | m + 10 => omega
  rcases hd with rfl | ⟨k, hk, rfl⟩
  · exact hdig (n % 10) (Nat.mod_lt n (by decide))
  · exact hdig k hk

private theorem readDigits_natDigits_notDigit (n : Nat) (rest : List Char) (hrest : NotDigitHead rest) :
    TargetIR.readDigits 0 (TargetIR.natDigits n ++ rest) = (n, rest) := by
  cases rest with
  | nil => simpa [List.append_nil] using readDigits_natDigits_eof n
  | cons c cs =>
    have hnot : TargetIR.charDigit? c = none := by
      unfold TargetIR.charDigit?
      split <;> simp_all [NotDigitHead, isDigitChar]
    exact readDigits_natDigits_delim n c cs hnot

private theorem parseNat_append (n : Nat) (rest : List Char) (hrest : NotDigitHead rest) :
    Parse.parseNat ((PP.ppInt n).toList ++ rest) = some (n, rest) := by
  have hlist : (PP.ppInt n).toList = TargetIR.natDigits n := by simp [PP.ppInt, TargetIR.ppInt]
  rw [hlist]
  rcases natDigits_nonempty_digit n with ⟨c, cs, hc, heq⟩
  unfold Parse.parseNat
  rw [heq, List.cons_append]
  simp only [hc, ↓reduceIte, ← List.cons_append, ← heq]
  rw [readDigits_natDigits_notDigit n rest hrest]

private theorem hexVal_hexDigit (k : Nat) (hk : k < 16) :
    hexVal? (PP.hexDigit k) = some k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | m + 16 => omega

private theorem parseHex16Aux_toHex16Aux (k : Nat) (x acc : Nat) (tail rest : List Char)
    (hx : x < 16 ^ k) :
    Parse.parseHex16Aux k acc (PP.toHex16Aux k x tail ++ rest) =
      some (acc * 16 ^ k + x, tail ++ rest) := by
  induction k generalizing x acc tail with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0
    simp [PP.toHex16Aux, Parse.parseHex16Aux]
  | succ k ih =>
    simp only [PP.toHex16Aux]
    have hdiv : x / 16 < 16 ^ k := by
      have hpow : 16 ^ (k + 1) = 16 ^ k * 16 := Nat.pow_succ 16 k
      omega
    have hmod : x % 16 < 16 := Nat.mod_lt x (by decide)
    have hrec := ih (x / 16) acc (PP.hexDigit (x % 16) :: tail) hdiv
    have hstep : ∀ (n : Nat) (a : Nat) (cs1 cs2 : List Char) (v : Nat),
        Parse.parseHex16Aux n a cs1 = some (v, cs2) →
        ∀ c d cs3, cs2 = c :: cs3 → hexVal? c = some d →
        Parse.parseHex16Aux (n + 1) a cs1 = some (v * 16 + d, cs3) := by
      intro n
      induction n with
      | zero =>
        intro a cs1 cs2 v h0 c d cs3 hcs hhex
        simp only [Parse.parseHex16Aux, Option.some.injEq, Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, rfl⟩
        subst hcs
        simp [Parse.parseHex16Aux, hhex]
      | succ m ihm =>
        intro a cs1 cs2 v hm c d cs3 hcs hhex
        cases cs1 with
        | nil => simp [Parse.parseHex16Aux] at hm
        | cons c0 cs0 =>
          simp only [Parse.parseHex16Aux] at hm ⊢
          cases h0 : hexVal? c0 with
          | none => simp [h0] at hm
          | some d0 =>
            simp only [h0] at hm ⊢
            exact ihm (a * 16 + d0) cs0 cs2 v hm c d cs3 hcs hhex
    have hres := hstep k acc (PP.toHex16Aux k (x / 16) (PP.hexDigit (x % 16) :: tail) ++ rest)
      ((PP.hexDigit (x % 16) :: tail) ++ rest) (acc * 16 ^ k + x / 16) hrec
      (PP.hexDigit (x % 16)) (x % 16) (tail ++ rest) rfl (hexVal_hexDigit (x % 16) hmod)
    rw [hres]
    congr 2
    have hdm : x / 16 * 16 + x % 16 = x := by
      have := Nat.div_add_mod x 16
      omega
    calc (acc * 16 ^ k + x / 16) * 16 + x % 16
        = acc * 16 ^ k * 16 + (x / 16 * 16 + x % 16) := by rw [Nat.add_mul, Nat.add_assoc]
      _ = acc * (16 ^ k * 16) + x := by rw [Nat.mul_assoc, hdm]
      _ = acc * 16 ^ (k + 1) + x := by rw [← Nat.pow_succ]

private theorem parseHex64_append (bv : BitVec 64) (rest : List Char) :
    Parse.parseHex64 ((PP.ppFloatHex .f64 bv).toList ++ rest) = some (bv, rest) := by
  have hlt : bv.toNat < 16 ^ 16 := by
    have h2 := bv.isLt
    omega
  have htoU64 : bv.toNat.toUInt64.toNat = bv.toNat := by
    change bv.toNat % 2 ^ 64 = bv.toNat
    exact Nat.mod_eq_of_lt bv.isLt
  have hstr : (PP.ppFloatHex .f64 bv).toList = '0' :: 'x' :: PP.toHex16Aux 16 bv.toNat [] := by
    change ("0x" ++ String.ofList (PP.toHex16Aux 16 bv.toNat.toUInt64.toNat [])).toList = _
    simp only [str_append_toList, String.toList_ofList, htoU64, tl_0x]
    rfl
  rw [hstr, List.cons_append, List.cons_append]
  change (match Parse.parseHex16Aux 16 0 (PP.toHex16Aux 16 bv.toNat [] ++ rest) with
    | some (n, rest') => some (BitVec.ofNat 64 n, rest')
    | none => none) = some (bv, rest)
  rw [parseHex16Aux_toHex16Aux 16 bv.toNat 0 [] rest hlt]
  simp [BitVec.ofNat_toNat]

mutual
private theorem typeDepth_le_len (ty : LLVMType) : PP.typeDepth ty ≤ (PP.typeChars ty).length + 1 := by
  cases ty with
  | void => simp [PP.typeDepth, PP.typeChars]
  | int w => cases w <;> simp [PP.typeDepth, PP.typeChars]
  | float fw => cases fw <;> simp [PP.typeDepth, PP.typeChars]
  | ptr as_ => by_cases h : as_ == 0 <;> simp [PP.typeDepth, PP.typeChars, h]
  | structFields packed fs =>
    cases packed <;> cases fs with
    | nil => simp [PP.typeDepth, PP.fieldsDepth, PP.typeChars]
    | cons h t =>
      simp only [PP.typeDepth, PP.fieldsDepth, PP.typeChars, List.length_append, List.length_cons, List.length_nil]
      have hh := typeDepth_le_len h
      have ht := fieldsDepth_le_len t
      have hmax : Nat.max (PP.typeDepth h) (PP.fieldsDepth t) ≤ (PP.typeChars h).length + (PP.fieldsTailChars t).length + 1 :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      omega
  | array n et =>
    have he := typeDepth_le_len et
    simp only [PP.typeDepth, PP.typeChars, List.length_append, List.length_cons, List.length_nil]
    omega
  | vec n et =>
    have he := typeDepth_le_len et
    simp only [PP.typeDepth, PP.typeChars, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem fieldsDepth_le_len (fs : LLVMTypeFields) : PP.fieldsDepth fs ≤ (PP.fieldsTailChars fs).length + 1 := by
  cases fs with
  | nil => simp [PP.fieldsDepth, PP.fieldsTailChars]
  | cons h t =>
    have hh := typeDepth_le_len h
    have ht := fieldsDepth_le_len t
    simp only [PP.fieldsDepth, PP.fieldsTailChars, List.length_append, List.length_cons, List.length_nil]
    have hmax : Nat.max (PP.typeDepth h) (PP.fieldsDepth t) ≤ (PP.typeChars h).length + (PP.fieldsTailChars t).length + 1 :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    omega
end

private theorem parseTypeFull_append (ty : LLVMType) (rest : List Char)
    (hsuf : PP.ValidTypeSuffix rest) :
    Parse.parseTypeFull ((PP.ppType ty).toList ++ rest) = some (ty, rest) := by
  have hchars : (PP.ppType ty).toList = PP.typeChars ty := by simp [PP.ppType]
  rw [hchars]
  unfold Parse.parseTypeFull
  have hle : PP.typeDepth ty ≤ (PP.typeChars ty ++ rest).length + 1 := by
    have h1 := typeDepth_le_len ty
    simp only [List.length_append]
    omega
  have hfull := parseType_roundtrip ((PP.typeChars ty ++ rest).length + 1) ty rest hle hsuf
  split
  · rename_i r hfast
    by_cases hk : Parse.parseTypeFastFuel ≤ (PP.typeChars ty ++ rest).length + 1
    · rw [← hfull, (parseType_fuel_mono _).1 _ _ _ hfast hk]
    · rw [← hfast]
      exact parseType_roundtrip _ ty rest (by omega) hsuf
  · exact hfull

private theorem parseIntWidth_append (w : IntWidth) (rest : List Char)
    (hrest : ∀ c cs, rest = c :: cs → c ≠ '2' ∧ c ≠ '6') :
    Parse.parseIntWidth (w.pp.toList ++ rest) = some (w, rest) := by
  cases w with
  | i1 =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      have h := hrest c cs rfl
      have h1 : IntWidth.i1.pp.toList ++ c :: cs = 'i' :: '1' :: c :: cs := rfl
      rw [h1]
      unfold Parse.parseIntWidth
      split <;> simp_all
  | i8 | i16 | i32 | i64 | i128 | i256 | i512 => rfl

private theorem parseFloatWidth_append (fw : FloatWidth) (rest : List Char) :
    Parse.parseFloatWidth (fw.pp.toList ++ rest) = some (fw, rest) := by
  cases fw <;> rfl

private theorem parsePtrAddrSpace_append (as_ : AddrSpace) (rest : List Char)
    (hsuf : PP.ValidTypeSuffix rest) :
    Parse.parsePtrAddrSpace ((PP.ppPtr as_).toList ++ rest) = some (as_, rest) := by
  have hchars : (PP.ppPtr as_).toList = PP.typeChars (.ptr as_) := by simp [PP.ppPtr, PP.ppType]
  rw [hchars]
  by_cases hz : as_ == 0
  · have ha : as_ = 0 := beq_iff_eq.mp hz
    subst ha
    cases hsuf with
    | nil | comma _ | closeBrace _ | closeBracket _ | closeAngle _ | closeParen _ | newline _ => rfl
    | spaceNeA c cs hc =>
      simp only [PP.typeChars, beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      unfold Parse.parsePtrAddrSpace
      split <;> simp_all
    | spaceANeD c cs hc =>
      simp only [PP.typeChars, beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      unfold Parse.parsePtrAddrSpace
      split <;> simp_all
  · simp only [PP.typeChars, hz, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.append_assoc, List.nil_append]
    simp only [Parse.parsePtrAddrSpace]
    rw [readDigits_natDigits_delim as_ ')' rest rfl]
    rfl

private theorem parseOverflowFlags_append (fl : OverflowFlags) (rest : List Char)
    (hrest : ∀ cs, rest = ' ' :: cs → cs.head? ≠ some 'n') :
    Parse.parseOverflowFlags ((PP.ppFlags fl).toList ++ rest) = (fl, rest) := by
  cases fl with
  | nswNuw | nuw => rfl
  | nsw =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      by_cases hc : c = ' '
      · subst hc
        have hn := hrest cs rfl
        cases cs with
        | nil => rfl
        | cons c2 cs2 =>
          have hne : c2 ≠ 'n' := by simpa using hn
          change Parse.parseOverflowFlags (' ' :: 'n' :: 's' :: 'w' :: ' ' :: c2 :: cs2) = _
          unfold Parse.parseOverflowFlags
          split <;> simp_all
      · change Parse.parseOverflowFlags (' ' :: 'n' :: 's' :: 'w' :: c :: cs) = _
        unfold Parse.parseOverflowFlags
        split <;> simp_all
  | none =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      by_cases hc : c = ' '
      · subst hc
        have hn := hrest cs rfl
        cases cs with
        | nil => rfl
        | cons c2 cs2 =>
          have hne : c2 ≠ 'n' := by simpa using hn
          change Parse.parseOverflowFlags (' ' :: c2 :: cs2) = _
          unfold Parse.parseOverflowFlags
          split <;> simp_all
      · change Parse.parseOverflowFlags (c :: cs) = _
        unfold Parse.parseOverflowFlags
        split <;> simp_all

private theorem parseExact_append (ex : Bool) (c : Char) (cs : List Char) (hc : c ≠ 'e') :
    Parse.parseExact ((PP.ppExact ex).toList ++ ' ' :: c :: cs) = (ex, ' ' :: c :: cs) := by
  cases ex with
  | true => rfl
  | false =>
    change Parse.parseExact (' ' :: c :: cs) = _
    unfold Parse.parseExact
    split <;> simp_all

private theorem parseICmp_append (p : ICmpPred) (rest : List Char) :
    Parse.parseICmp ((PP.ppICmp p).toList ++ rest) = some (p, rest) := by
  cases p <;> rfl

private theorem parseFCmp_append (p : FCmpPred) (rest : List Char) :
    Parse.parseFCmp ((PP.ppFCmp p).toList ++ rest) = some (p, rest) := by
  cases p <;> rfl

private theorem parseRMW_append (op : AtomicRMWOp) (rest : List Char) :
    Parse.parseRMW ((PP.ppRMW op).toList ++ rest) = some (op, rest) := by
  cases op <;> rfl

private theorem parseOrdering_append (ord : AtomicOrdering) (rest : List Char) :
    Parse.parseOrdering ((PP.ppOrdering ord).toList ++ rest) = some (ord, rest) := by
  cases ord <;> rfl

private theorem parseCC_append (cc : CallingConv) (rest : List Char) :
    Parse.parseCC ((PP.ppCC cc).toList ++ rest) = some (cc, rest) := by
  cases cc <;> rfl

private theorem parseAttr_append (a : ParamAttr) (rest : List Char) :
    Parse.parseAttr ((PP.ppAttr a).toList ++ rest) = some (a, rest) := by
  cases a <;> rfl

private theorem parseAlign_append (a : Nat) (rest : List Char)
    (ha : ValidAlign a) (hnd : NotDigitHead rest) (hnc : NotCommaHead rest) :
    Parse.parseAlign ((PP.ppAlign a).toList ++ rest) = (a, rest) := by
  by_cases hz : a == 0
  · have ha0 : a = 0 := beq_iff_eq.mp hz
    subst ha0
    simp only [PP.ppAlign, beq_self_eq_true, Bool.not_true, Bool.false_and, ↓reduceIte, tl_empty, List.nil_append]
    cases rest with
    | nil => rfl
    | cons c cs =>
      have hne : c ≠ ',' := hnc
      unfold Parse.parseAlign
      split <;> simp_all
  · have hpow : isPow2 a = true := by
      rcases ha with h0 | hp
      · subst h0; simp at hz
      · exact hp
    have hcond : (a != 0 && isPow2 a) = true := by simp [bne, hz, hpow]
    simp only [PP.ppAlign, hcond, ↓reduceIte, str_append_toList, tl_align, List.cons_append, List.nil_append]
    simp only [Parse.parseAlign]
    rw [parseNat_append a rest hnd]

private theorem ppBareVal_eq_ppVal_of_wf (ty : LLVMType) (op : Operand) (hwf : WellFormedOp ty op) :
    PP.ppBareVal ty op = PP.ppVal op := by
  unfold PP.ppBareVal PP.ppBareValAux
  cases op with
  | reg _ | global _ | constInt _ _ | constFloat _ _ | constNull | constUndef | poison => rfl
  | aggNil | aggCons _ _ => exact False.elim hwf
  | constZero =>
    cases ty with
    | void | structFields _ _ | array _ _ | vec _ _ => rfl
    | int _ | float _ | ptr _ => exact False.elim hwf

private theorem parseOp_raw_append (ty : LLVMType) (op : Operand) (rest : List Char)
    (hwf : WellFormedRawOp ty op) (hni : NotIdentHead rest) (hnd : NotDigitHead rest) :
    Parse.parseOp ty ((PP.ppVal op).toList ++ rest) = some (op, rest) := by
  cases op with
  | reg r =>
    simp only [PP.ppVal, str_append_toList, tl_pct, List.cons_append, List.nil_append]
    simp only [Parse.parseOp]
    rw [parseIdent_append r rest hwf hni]
  | global g =>
    simp only [PP.ppVal, str_append_toList, tl_at, List.cons_append, List.nil_append]
    simp only [Parse.parseOp]
    rw [parseIdent_append g rest hwf hni]
  | constNull => rfl
  | constUndef => rfl
  | constZero => rfl
  | poison => rfl
  | aggNil | aggCons _ _ => exact False.elim hwf
  | constFloat fw bv =>
    cases fw with
    | f32 => exact False.elim hwf
    | f64 =>
      subst hwf
      have htoU64 : bv.toNat.toUInt64.toNat = bv.toNat := by
        change bv.toNat % 2 ^ 64 = bv.toNat
        exact Nat.mod_eq_of_lt bv.isLt
      have hstr : (PP.ppVal (.constFloat .f64 bv)).toList = '0' :: 'x' :: PP.toHex16Aux 16 bv.toNat [] := by
        change ("0x" ++ String.ofList (PP.toHex16Aux 16 bv.toNat.toUInt64.toNat [])).toList = _
        simp only [str_append_toList, String.toList_ofList, htoU64, tl_0x]
        rfl
      have hpe := parseHex64_append bv rest
      rw [hstr, List.cons_append, List.cons_append]
      change (match Parse.parseHex64 ('0' :: 'x' :: (PP.toHex16Aux 16 bv.toNat [] ++ rest)) with
        | some (bv1, rest') => some (Operand.constFloat .f64 bv1, rest')
        | none => none) = some (Operand.constFloat .f64 bv, rest)
      have hre : '0' :: 'x' :: (PP.toHex16Aux 16 bv.toNat [] ++ rest) = (PP.ppFloatHex .f64 bv).toList ++ rest := by
        simpa [PP.ppVal] using congrArg (· ++ rest) hstr.symm
      rw [hre, hpe]
  | constInt w bv =>
    subst hwf
    rcases natDigits_nonempty_digit bv.toNat with ⟨c, cs, hc, heq⟩
    have hlist : (PP.ppVal (.constInt w bv)).toList = c :: cs := by
      simp [PP.ppVal, PP.ppInt, TargetIR.ppInt, heq]
    have hne : c ≠ '%' ∧ c ≠ '@' ∧ c ≠ 'n' ∧ c ≠ 'u' ∧ c ≠ 'z' ∧ c ≠ 'p' := by
      simp only [isDigitChar, Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp at hc
    rw [hlist, List.cons_append]
    unfold Parse.parseOp
    split <;> try simp_all
    rw [← List.cons_append, ← hlist]
    have hpn := parseNat_append bv.toNat rest hnd
    simp only [PP.ppVal]
    rw [hpn]
    simp [BitVec.ofNat_toNat]

private theorem wellFormedOp_toRaw (ty : LLVMType) (op : Operand) (h : WellFormedOp ty op) :
    WellFormedRawOp ty op := by
  cases op with
  | reg _ | global _ | constInt _ _ | constUndef | poison | aggNil | aggCons _ _ => exact h
  | constFloat fw _ => cases fw <;> exact h
  | constNull => trivial
  | constZero => trivial

private theorem op_head_ne_a (ty : LLVMType) (op : Operand) (h : WellFormedRawOp ty op) :
    ∃ c cs, c ≠ 'a' ∧ (PP.ppVal op).toList = c :: cs := by
  cases op with
  | reg r => exact ⟨'%', r.toList, by decide, by simp [PP.ppVal, str_append_toList, tl_pct]⟩
  | global g => exact ⟨'@', g.toList, by decide, by simp [PP.ppVal, str_append_toList, tl_at]⟩
  | constNull => exact ⟨'n', _, by decide, rfl⟩
  | constUndef => exact ⟨'u', _, by decide, rfl⟩
  | constZero => exact ⟨'z', _, by decide, rfl⟩
  | poison => exact ⟨'p', _, by decide, rfl⟩
  | aggNil | aggCons _ _ => exact False.elim h
  | constFloat fw bv =>
    cases fw with
    | f32 => exact False.elim h
    | f64 =>
      refine ⟨'0', 'x' :: PP.toHex16Aux 16 bv.toNat.toUInt64.toNat [], by decide, ?_⟩
      change ("0x" ++ String.ofList (PP.toHex16Aux 16 bv.toNat.toUInt64.toNat [])).toList = _
      simp only [str_append_toList, String.toList_ofList, tl_0x]
      rfl
  | constInt w bv =>
    rcases natDigits_nonempty_digit bv.toNat with ⟨c, cs, hc, heq⟩
    have hne : c ≠ 'a' := by intro hca; subst hca; simp [isDigitChar] at hc
    exact ⟨c, cs, hne, by simp [PP.ppVal, PP.ppInt, TargetIR.ppInt, heq]⟩

private theorem parseTypedOp_append (ty : LLVMType) (op : Operand) (rest : List Char)
    (hwf : WellFormedOp ty op) (hni : NotIdentHead rest) (hnd : NotDigitHead rest) :
    Parse.parseTypedOp ((PP.ppTypedOperand ty op).toList ++ rest) = some ((ty, op), rest) := by
  unfold PP.ppTypedOperand
  rw [ppBareVal_eq_ppVal_of_wf ty op hwf]
  rcases op_head_ne_a ty op (wellFormedOp_toRaw ty op hwf) with ⟨c, cs, hca, hop⟩
  simp only [str_append_toList, List.append_assoc, tl_sp, List.cons_append, List.nil_append]
  simp only [Parse.parseTypedOp]
  have hsuf : PP.ValidTypeSuffix (' ' :: ((PP.ppVal op).toList ++ rest)) := by
    rw [hop, List.cons_append]
    exact .spaceNeA c (cs ++ rest) hca
  rw [parseTypeFull_append ty _ hsuf]
  simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
  rw [parseOp_raw_append ty op rest (wellFormedOp_toRaw ty op hwf) hni hnd]

/-! ### Instruction, Phi, Terminator, Block, Fn, Global, Extern, Module inversion -/

private theorem typeChars_head_ne_fastcc (ty : LLVMType) (rest r : List Char) :
    PP.typeChars ty ++ rest ≠ 'f' :: 'a' :: 's' :: 't' :: 'c' :: 'c' :: ' ' :: r := by
  cases ty with
  | void => intro h; cases h
  | int w => cases w <;> intro h <;> cases h
  | float fw => cases fw <;> intro h <;> cases h
  | ptr as_ => by_cases hz : as_ == 0 <;> simp [PP.typeChars, hz] <;> intro h <;> cases h
  | structFields packed fs => cases packed <;> cases fs <;> intro h <;> cases h
  | array _ _ => intro h; cases h
  | vec _ _ => intro h; cases h

private theorem typeChars_head_ne_coldcc (ty : LLVMType) (rest r : List Char) :
    PP.typeChars ty ++ rest ≠ 'c' :: 'o' :: 'l' :: 'd' :: 'c' :: 'c' :: ' ' :: r := by
  cases ty with
  | void => intro h; cases h
  | int w => cases w <;> intro h <;> cases h
  | float fw => cases fw <;> intro h <;> cases h
  | ptr as_ => by_cases hz : as_ == 0 <;> simp [PP.typeChars, hz] <;> intro h <;> cases h
  | structFields packed fs => cases packed <;> cases fs <;> intro h <;> cases h
  | array _ _ => intro h; cases h
  | vec _ _ => intro h; cases h

private theorem typeChars_head_ne_amdgpu_kernel (ty : LLVMType) (rest r : List Char) :
    PP.typeChars ty ++ rest ≠
      'a' :: 'm' :: 'd' :: 'g' :: 'p' :: 'u' :: '_' :: 'k' :: 'e' :: 'r' :: 'n' :: 'e' :: 'l' :: ' ' :: r := by
  cases ty with
  | void => intro h; cases h
  | int w => cases w <;> intro h <;> cases h
  | float fw => cases fw <;> intro h <;> cases h
  | ptr as_ => by_cases hz : as_ == 0 <;> simp [PP.typeChars, hz] <;> intro h <;> cases h
  | structFields packed fs => cases packed <;> cases fs <;> intro h <;> cases h
  | array _ _ => intro h; cases h
  | vec _ _ => intro h; cases h

private theorem parseCallCC_append (cc : CallingConv) (retTy : LLVMType) (rest : List Char) :
    let ccStr := if cc == .ccc then "" else PP.ppCC cc ++ " "
    Parse.parseCallCC (ccStr.toList ++ (PP.ppType retTy).toList ++ rest) =
      (cc, (PP.ppType retTy).toList ++ rest) := by
  cases cc with
  | fastcc => rfl
  | coldcc => rfl
  | amdgpu_kernel => rfl
  | ccc =>
    simp only [beq_self_eq_true, ↓reduceIte, tl_empty, List.nil_append]
    have hchars : (PP.ppType retTy).toList = PP.typeChars retTy := by simp [PP.ppType]
    rw [hchars]
    unfold Parse.parseCallCC
    split
    · rename_i r heq; exact False.elim (typeChars_head_ne_fastcc retTy rest r heq)
    · rename_i r heq; exact False.elim (typeChars_head_ne_coldcc retTy rest r heq)
    · rename_i r heq; exact False.elim (typeChars_head_ne_amdgpu_kernel retTy rest r heq)
    · rfl

private theorem typeChars_head_ne_rp (ty : LLVMType) (rest r : List Char) :
    PP.typeChars ty ++ rest ≠ ')' :: r := by
  cases ty with
  | void => intro h; cases h
  | int w => cases w <;> intro h <;> cases h
  | float fw => cases fw <;> intro h <;> cases h
  | ptr as_ => by_cases hz : as_ == 0 <;> simp [PP.typeChars, hz] <;> intro h <;> cases h
  | structFields pk fs => cases pk <;> cases fs <;> intro h <;> cases h
  | array _ _ => intro h; cases h
  | vec _ _ => intro h; cases h

private theorem parseGepIdxs_append (idxs : List (IntWidth × Operand)) (rest : List Char)
    (fuel : Nat) (hf : idxs.length < fuel)
    (hwf : ∀ p ∈ idxs, WellFormedRawOp (.int p.1) p.2)
    (hnc : NotCommaHead rest) (hni : NotIdentHead rest) (hnd : NotDigitHead rest) :
    Parse.parseGepIdxs fuel
      ((String.join (idxs.map fun (w, op) => ", " ++ w.pp ++ " " ++ PP.ppVal op)).toList ++ rest) =
      some (idxs, rest) := by
  induction idxs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.map_nil, String.join, tl_empty, List.nil_append]
      cases rest with
      | nil => rfl
      | cons c cs =>
        have hne : c ≠ ',' := hnc
        unfold Parse.parseGepIdxs
        split <;> simp_all
  | cons p ps ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rcases p with ⟨w, op⟩
      have hwf0 := hwf (w, op) (List.mem_cons_self ..)
      have hwfRest : ∀ q ∈ ps, WellFormedRawOp (.int q.1) q.2 := fun q hq => hwf q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, String.join, List.foldl_cons, String.empty_append]
      rw [str_join_append]
      simp only [str_append_toList, List.append_assoc, tl_comma, tl_sp, List.cons_append, List.nil_append]
      simp only [Parse.parseGepIdxs]
      rw [parseIntWidth_append w _ (fun c _ h => by injection h with hc; subst hc; decide)]
      simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
      have htailH : NotIdentHead ((String.join (ps.map fun (w, op) => ", " ++ w.pp ++ " " ++ PP.ppVal op)).toList ++ rest) ∧
                    NotDigitHead ((String.join (ps.map fun (w, op) => ", " ++ w.pp ++ " " ++ PP.ppVal op)).toList ++ rest) := by
        cases ps with
        | nil => exact ⟨hni, hnd⟩
        | cons q qs =>
          rw [List.map_cons, String.join, List.foldl_cons, String.empty_append, str_join_append]
          simp [str_append_toList, tl_comma, NotIdentHead, NotDigitHead, isIdentChar, isDigitChar]
      rw [parseOp_raw_append (.int w) op _ hwf0 htailH.1 htailH.2]
      simp only [Bind.bind, Option.bind]
      rw [ih f (by simp at hf; omega) hwfRest]

private theorem parseExtAttrSuffix_space_ne (c : Char) (cs : List Char) (hc : c ≠ 'z' ∧ c ≠ 's') :
    Parse.parseExtAttrSuffix (' ' :: c :: cs) = (none, ' ' :: c :: cs) := by
  unfold Parse.parseExtAttrSuffix
  split
  · rename_i r heq; simp_all
  · rename_i r heq; simp_all
  · rfl

private theorem parseExtAttrSuffix_at_zeroinitializer (rest : List Char) :
    Parse.parseExtAttrSuffix
        (' ' :: 'z' :: 'e' :: 'r' :: 'o' :: 'i' :: 'n' :: 'i' :: 't' :: 'i' :: 'a' :: 'l' ::
          'i' :: 'z' :: 'e' :: 'r' :: rest) =
      (none, ' ' :: 'z' :: 'e' :: 'r' :: 'o' :: 'i' :: 'n' :: 'i' :: 't' :: 'i' :: 'a' :: 'l' ::
          'i' :: 'z' :: 'e' :: 'r' :: rest) := by
  unfold Parse.parseExtAttrSuffix
  split
  · rename_i r heq; simp at heq
  · rename_i r heq; simp at heq
  · rfl

private theorem op_head_not_attr (ty : LLVMType) (op : Operand) (h : WellFormedRawOp ty op)
    (hne : op ≠ .constZero) :
    ∃ c cs, c ≠ 'a' ∧ c ≠ 'z' ∧ c ≠ 's' ∧ (PP.ppVal op).toList = c :: cs := by
  cases op with
  | constZero => exact absurd rfl hne
  | reg r => exact ⟨'%', r.toList, by decide, by decide, by decide,
      by simp [PP.ppVal, str_append_toList, tl_pct]⟩
  | global g => exact ⟨'@', g.toList, by decide, by decide, by decide,
      by simp [PP.ppVal, str_append_toList, tl_at]⟩
  | constNull => exact ⟨'n', _, by decide, by decide, by decide, rfl⟩
  | constUndef => exact ⟨'u', _, by decide, by decide, by decide, rfl⟩
  | poison => exact ⟨'p', _, by decide, by decide, by decide, rfl⟩
  | aggNil | aggCons _ _ => exact False.elim h
  | constFloat fw bv =>
    cases fw with
    | f32 => exact False.elim h
    | f64 =>
      refine ⟨'0', 'x' :: PP.toHex16Aux 16 bv.toNat.toUInt64.toNat [], by decide, by decide, by decide, ?_⟩
      change ("0x" ++ String.ofList (PP.toHex16Aux 16 bv.toNat.toUInt64.toNat [])).toList = _
      simp only [str_append_toList, String.toList_ofList, tl_0x]
      rfl
  | constInt w bv =>
    rcases natDigits_nonempty_digit bv.toNat with ⟨c, cs, hc, heq⟩
    have hne' : c ≠ 'a' ∧ c ≠ 'z' ∧ c ≠ 's' := by
      simp only [isDigitChar, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨by intro h1; subst h1; simp at hc, by intro h1; subst h1; simp at hc,
        by intro h1; subst h1; simp at hc⟩
    exact ⟨c, cs, hne'.1, hne'.2.1, hne'.2.2, by simp [PP.ppVal, PP.ppInt, TargetIR.ppInt, heq]⟩

private theorem parseExtAttrSuffix_at_op (ty : LLVMType) (op : Operand) (rest : List Char)
    (h : WellFormedRawOp ty op) :
    Parse.parseExtAttrSuffix (' ' :: ((PP.ppVal op).toList ++ rest)) =
      (none, ' ' :: ((PP.ppVal op).toList ++ rest)) := by
  by_cases hc : op = .constZero
  · subst hc
    exact parseExtAttrSuffix_at_zeroinitializer rest
  · rcases op_head_not_attr ty op h hc with ⟨c, cs, _, hz, hs, hop⟩
    rw [hop, List.cons_append]
    exact parseExtAttrSuffix_space_ne c (cs ++ rest) ⟨hz, hs⟩

private theorem parseCallArg_append (ty : LLVMType) (a : Option ParamAttr) (op : Operand)
    (rest : List Char) (hwf : WellFormedOp ty op)
    (ha : a = none ∨ a = some .zeroext ∨ a = some .signext)
    (hni : NotIdentHead rest) (hnd : NotDigitHead rest) :
    Parse.parseCallArg ((PP.ppCallArg ty a op).toList ++ rest) = some ((ty, op), a, rest) := by
  unfold PP.ppCallArg
  rw [ppBareVal_eq_ppVal_of_wf ty op hwf]
  simp only [str_append_toList, List.append_assoc, tl_sp, List.cons_append, List.nil_append]
  simp only [Parse.parseCallArg]
  have hsuf : PP.ValidTypeSuffix ((PP.ppExtAttr a).toList ++ ' ' :: ((PP.ppVal op).toList ++ rest)) := by
    rcases ha with rfl | rfl | rfl
    · simp only [PP.ppExtAttr, tl_empty, List.nil_append]
      rcases op_head_ne_a ty op (wellFormedOp_toRaw ty op hwf) with ⟨c, cs, hca, hop⟩
      rw [hop, List.cons_append]
      exact .spaceNeA c (cs ++ rest) hca
    · simp [PP.ppExtAttr, tl_spZeroext, str_append_toList]; exact .spaceNeA 'z' _ (by decide)
    · simp [PP.ppExtAttr, tl_spSignext, str_append_toList]; exact .spaceNeA 's' _ (by decide)
  rw [parseTypeFull_append ty _ hsuf]
  simp only [Bind.bind, Option.bind]
  have hsufA : Parse.parseExtAttrSuffix
      ((PP.ppExtAttr a).toList ++ ' ' :: ((PP.ppVal op).toList ++ rest)) =
      (a, ' ' :: ((PP.ppVal op).toList ++ rest)) := by
    rcases ha with rfl | rfl | rfl
    · simp only [PP.ppExtAttr, tl_empty, List.nil_append]
      exact parseExtAttrSuffix_at_op ty op rest (wellFormedOp_toRaw ty op hwf)
    · show Parse.parseExtAttrSuffix (" zeroext".toList ++ ' ' :: ((PP.ppVal op).toList ++ rest)) = _
      rw [tl_spZeroext]; rfl
    · show Parse.parseExtAttrSuffix (" signext".toList ++ ' ' :: ((PP.ppVal op).toList ++ rest)) = _
      rw [tl_spSignext]; rfl
  rw [hsufA]
  simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
  rw [parseOp_raw_append ty op rest (wellFormedOp_toRaw ty op hwf) hni hnd]

private theorem parseCallArgsAux_step_done (f : Nat) (cs r1 : List Char) (arg : LLVMType × Operand)
    (a : Option ParamAttr)
    (hne : ∀ r, cs ≠ ')' :: r) (h : Parse.parseCallArg cs = some (arg, a, ')' :: r1)) :
    Parse.parseCallArgsAux (f + 1) cs = some (([arg], [a]), r1) := by
  cases cs with
  | nil => simp [Parse.parseCallArgsAux, h]
  | cons c cs =>
    by_cases hc : c = ')'
    · subst hc; exact absurd rfl (hne cs)
    · unfold Parse.parseCallArgsAux
      split
      · omega
      · rename_i r heq; injection heq with h1; exact absurd h1 hc
      · simp [h]

private theorem parseCallArgsAux_step_more (f : Nat) (cs r1 : List Char) (arg : LLVMType × Operand)
    (a : Option ParamAttr)
    (hne : ∀ r, cs ≠ ')' :: r) (h : Parse.parseCallArg cs = some (arg, a, ',' :: ' ' :: r1)) :
    Parse.parseCallArgsAux (f + 1) cs =
      Option.bind (Parse.parseCallArgsAux f r1) (fun p => some ((arg :: p.1.1, a :: p.1.2), p.2)) := by
  cases cs with
  | nil => simp [Parse.parseCallArgsAux, h]
  | cons c cs =>
    by_cases hc : c = ')'
    · subst hc; exact absurd rfl (hne cs)
    · conv => lhs; unfold Parse.parseCallArgsAux
      split
      · omega
      · rename_i r heq; injection heq with h1; exact absurd h1 hc
      · rename_i fuel' _ h1 _; injection h1 with hf; subst hf; simp [h]

private theorem parseCallArgsAux_step_cons (f : Nat) (ty : LLVMType) (op : Operand)
    (a : Option ParamAttr) (q : LLVMType × Operand) (qs : List (LLVMType × Operand))
    (b : Option ParamAttr) (bs : List (Option ParamAttr)) (rest : List Char) (tail : List Char)
    (hwf0 : WellFormedOp ty op)
    (ha : a = none ∨ a = some .zeroext ∨ a = some .signext)
    (hhd : ∀ t r, (PP.ppCallArg ty a op).toList ++ t ≠ ')' :: r)
    (hni : NotIdentHead (',' :: ' ' :: tail)) (hnd : NotDigitHead (',' :: ' ' :: tail))
    (hrec : Parse.parseCallArgsAux f tail = some ((q :: qs, b :: bs), rest)) :
    Parse.parseCallArgsAux (f + 1)
      ((PP.ppCallArg ty a op).toList ++ ',' :: ' ' :: tail) =
      some (((ty, op) :: q :: qs, a :: b :: bs), rest) := by
  rw [parseCallArgsAux_step_more f _ _ (ty, op) a (fun r hh => hhd _ r hh)
    (parseCallArg_append ty a op (',' :: ' ' :: tail) hwf0 ha hni hnd), hrec]
  rfl

private theorem parseCallArgsAux_append (args : List (LLVMType × Operand))
    (es : List (Option ParamAttr)) (hlen : es.length = args.length)
    (hes : ∀ a ∈ es, a = none ∨ a = some .zeroext ∨ a = some .signext)
    (rest : List Char) (fuel : Nat) (hf : args.length < fuel)
    (hwf : ∀ p ∈ args, WellFormedOp p.1 p.2) :
    Parse.parseCallArgsAux fuel
      ((String.intercalate ", " ((args.zip es).map fun p => PP.ppCallArg p.1.1 p.2 p.1.2)).toList ++ ')' :: rest) =
      some ((args, es), rest) := by
  induction args generalizing es fuel with
  | nil =>
    have hesNil : es = [] := by cases es <;> simp_all
    subst hesNil
    cases fuel with
    | zero => omega
    | succ f => rfl
  | cons p ps ih =>
    cases es with
    | nil => simp at hlen
    | cons a as =>
      cases fuel with
      | zero => omega
      | succ f =>
        rcases p with ⟨ty, op⟩
        have hwf0 := hwf (ty, op) (List.mem_cons_self ..)
        have hwfRest : ∀ q ∈ ps, WellFormedOp q.1 q.2 := fun q hq => hwf q (List.mem_cons_of_mem _ hq)
        have ha : a = none ∨ a = some .zeroext ∨ a = some .signext := hes a (by simp)
        have has : ∀ x ∈ as, x = none ∨ x = some .zeroext ∨ x = some .signext :=
          fun x hx => hes x (List.mem_cons_of_mem _ hx)
        have hhd : ∀ t r, (PP.ppCallArg ty a op).toList ++ t ≠ ')' :: r := by
          intro t r h
          have hc : (PP.ppCallArg ty a op).toList =
              PP.typeChars ty ++ ((PP.ppExtAttr a ++ " " ++ PP.ppBareVal ty op).toList) := by
            simp [PP.ppCallArg, PP.ppType, str_append_toList]
          rw [hc, List.append_assoc] at h
          exact typeChars_head_ne_rp ty _ r h
        cases hps : ps with
        | nil =>
          have hasNil : as = [] := by cases as <;> simp_all
          subst hasNil
          simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
            str_intercalate_cons]
          exact parseCallArgsAux_step_done f _ rest (ty, op) a (hhd (')' :: rest))
            (parseCallArg_append ty a op (')' :: rest) hwf0 ha
              (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar]))
        | cons q qs =>
          subst hps
          have hasPair : ∃ b bs, as = b :: bs := by
            cases as with
            | nil => simp at hlen
            | cons b bs => exact ⟨b, bs, rfl⟩
          rcases hasPair with ⟨b, bs, rfl⟩
          have hrec := ih (b :: bs) (by simp_all) (fun x hx => has x hx) f (by simp at hf; omega) hwfRest
          simp only [List.zip_cons_cons, List.map_cons] at hrec ⊢
          rw [str_intercalate_cons2]
          simp only [str_append_toList, List.append_assoc, tl_comma, List.cons_append, List.nil_append]
          exact parseCallArgsAux_step_cons f ty op a q qs b bs rest _ hwf0 ha hhd
            (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar]) hrec

private theorem parseMaskItems_append (mask : List Nat) (rest : List Char)
    (fuel : Nat) (hf : mask.length < fuel) :
    Parse.parseMaskItems fuel
      ((String.intercalate ", " (mask.map fun i => "i32 " ++ PP.ppInt i)).toList ++ '>' :: rest) =
      some (mask, rest) := by
  induction mask generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f => rfl
  | cons n ns ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      cases ns with
      | nil =>
        simp only [List.map_cons, List.map_nil, str_intercalate_cons, str_append_toList, tl_i32Sp,
          List.cons_append, List.nil_append]
        have hstep : ∀ xs, Parse.parseMaskItems (f + 1) ('i' :: '3' :: '2' :: ' ' :: xs) =
            Option.bind (Parse.parseNat xs) (fun p =>
              match p.2 with
              | '>' :: r => some ([p.1], r)
              | ',' :: ' ' :: r => Option.bind (Parse.parseMaskItems f r) (fun q => some (p.1 :: q.1, q.2))
              | _ => none) := fun _ => rfl
        rw [hstep, parseNat_append n ('>' :: rest) (by simp [NotDigitHead, isDigitChar])]
        rfl
      | cons m ms =>
        simp only [List.map_cons]
        rw [str_intercalate_cons2]
        simp only [str_append_toList, List.append_assoc,
          tl_i32Sp, tl_comma, List.cons_append, List.nil_append]
        have hstep : ∀ xs, Parse.parseMaskItems (f + 1) ('i' :: '3' :: '2' :: ' ' :: xs) =
            Option.bind (Parse.parseNat xs) (fun p =>
              match p.2 with
              | '>' :: r => some ([p.1], r)
              | ',' :: ' ' :: r => Option.bind (Parse.parseMaskItems f r) (fun q => some (p.1 :: q.1, q.2))
              | _ => none) := fun _ => rfl
        rw [hstep, parseNat_append n _ (by simp [NotDigitHead, isDigitChar, tl_comma])]
        simp only [Option.bind]
        have hrec := ih f (by simp at hf; omega)
        simp only [List.map_cons] at hrec
        rw [hrec]

private theorem parseNatTail_append (idxs : List Nat) (rest : List Char)
    (fuel : Nat) (hf : idxs.length < fuel)
    (hnc : NotCommaHead rest) (hnd : NotDigitHead rest) :
    Parse.parseNatTail fuel
      ((String.join (idxs.map fun i => ", " ++ PP.ppInt i)).toList ++ rest) =
      some (idxs, rest) := by
  induction idxs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.map_nil, String.join, tl_empty, List.nil_append]
      cases rest with
      | nil => rfl
      | cons c cs =>
        have hne : c ≠ ',' := hnc
        unfold Parse.parseNatTail
        split <;> simp_all
  | cons n ns ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.map_cons, String.join, List.foldl_cons, String.empty_append]
      rw [str_join_append]
      simp only [str_append_toList, List.append_assoc, tl_comma, List.cons_append, List.nil_append]
      simp only [Parse.parseNatTail]
      have hndTail : NotDigitHead ((String.join (ns.map fun i => ", " ++ PP.ppInt i)).toList ++ rest) := by
        cases ns with
        | nil => exact hnd
        | cons m ms =>
          rw [List.map_cons, String.join, List.foldl_cons, String.empty_append, str_join_append]
          simp [str_append_toList, tl_comma, NotDigitHead, isDigitChar]
      rw [parseNat_append n _ hndTail]
      simp only [Bind.bind, Option.bind]
      rw [ih f (by simp at hf; omega)]

private theorem zip_take_right_args (xs : List (LLVMType × Operand))
    (ys : List (Option ParamAttr)) :
    xs.zip ys = xs.zip (ys.take xs.length) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simpa using ih ys

private theorem callArgs_len_le (args : List (LLVMType × Operand)) (es : List (Option ParamAttr))
    (hlen : es.length = args.length) (rest : List Char) :
    args.length <
      ((String.intercalate ", " ((args.zip es).map fun p => PP.ppCallArg p.1.1 p.2 p.1.2)).toList ++
        ')' :: rest).length + 1 := by
  induction args generalizing es with
  | nil => simp
  | cons p ps ih =>
    cases es with
    | nil => simp at hlen
    | cons a as =>
      rcases p with ⟨ty, op⟩
      cases ps with
      | nil =>
        simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
          str_intercalate_cons, List.length_append, List.length_cons, List.length_nil]
        omega
      | cons q qs =>
        have hasPair : ∃ b bs, as = b :: bs := by
          cases as with | nil => simp at hlen | cons b bs => exact ⟨b, bs, rfl⟩
        rcases hasPair with ⟨b, bs, rfl⟩
        have hrec := ih (b :: bs) (by simp_all)
        simp only [List.zip_cons_cons, List.map_cons, str_intercalate_cons2, str_append_toList,
          List.length_append, List.length_cons] at hrec ⊢
        have hcomma : ", ".toList.length = 2 := rfl
        omega

private def callArgAttrs (args : List (LLVMType × Operand)) (es : List (Option ParamAttr)) :
    List (Option ParamAttr) :=
  (es ++ List.replicate args.length none).take args.length

private theorem callArgAttrs_length (args : List (LLVMType × Operand)) (es : List (Option ParamAttr))
    (h : es = [] ∨ es.length = args.length) :
    (callArgAttrs args es).length = args.length := by
  unfold callArgAttrs
  rcases h with h | h
  · rw [h]; simp
  · simp [List.length_take, h]

private theorem callArgs_str (args : List (LLVMType × Operand)) (es : List (Option ParamAttr)) :
    (args.zip (es ++ List.replicate args.length none)).map
      (fun p => PP.ppCallArg p.1.1 p.2 p.1.2) =
    (args.zip (callArgAttrs args es)).map (fun p => PP.ppCallArg p.1.1 p.2 p.1.2) := by
  simp only [callArgAttrs]
  rw [zip_take_right_args]

private theorem callArgAttrs_known (args : List (LLVMType × Operand)) (es : List (Option ParamAttr))
    (h : ∀ a ∈ es, a = none ∨ a = some .zeroext ∨ a = some .signext) :
    ∀ a ∈ callArgAttrs args es, a = none ∨ a = some .zeroext ∨ a = some .signext := by
  intro a ha
  have hm : a ∈ es ++ List.replicate args.length none := by
    unfold callArgAttrs at ha
    exact List.mem_of_mem_take ha
  rcases List.mem_append.mp hm with h1 | h1
  · exact h a h1
  · have hnone : a = none := by
      simp only [List.mem_replicate] at h1
      exact h1.2
    exact Or.inl hnone

private theorem callArgAttrs_eq (args : List (LLVMType × Operand)) (es : List (Option ParamAttr))
    (hlen : es = [] ∨ es.length = args.length) :
    callArgAttrs args es = if es = [] then List.replicate args.length none else es := by
  rcases hlen with h | h
  · simp only [callArgAttrs, h, List.nil_append]
    rw [List.take_replicate]; simp [h]
  · have htake :
        (es ++ List.replicate args.length none).take args.length = es := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    unfold callArgAttrs
    rw [htake]
    by_cases hh : es = []
    · rw [hh]
      have : args.length = 0 := by rw [← h, hh]; rfl
      simp [this]
    · simp [hh]

private theorem callArgAttrs_parse (args : List (LLVMType × Operand)) (es : List (Option ParamAttr))
    (hall : ¬ es.all (fun a => a.isNone) ∨ es = [])
    (hlen : es = [] ∨ es.length = args.length) :
    (if args.isEmpty then ([] : List (Option ParamAttr))
     else if (callArgAttrs args es).all (fun a => a.isNone) then [] else callArgAttrs args es) = es := by
  rw [callArgAttrs_eq args es hlen]
  rcases hlen with h | hl
  · rw [h]; cases args with
    | nil => rfl
    | cons p ps => simp
  · cases hnn : args with
    | nil =>
      have h0 : es.length = 0 := by rw [hl, hnn]; rfl
      have : es = [] := List.length_eq_zero_iff.mp h0
      simp only [this, hnn]
      rfl
    | cons p ps =>
      by_cases hh : es = []
      · simp [hh]
      · simp only [hh, ↓reduceIte, List.isEmpty_cons]
        rcases hall with hall | hall
        · simp [hall]
        · exact absurd hall hh

private theorem parseCallCC_append_retExt (cc : CallingConv) (r : Option ParamAttr)
    (retTy : LLVMType) (rest : List Char)
    (hr : r = none ∨ r = some .zeroext ∨ r = some .signext) :
    let ccStr := if cc == .ccc then "" else PP.ppCC cc ++ " "
    Parse.parseCallCC (ccStr.toList ++ ((PP.ppRetExtAttr r).toList ++ ((PP.ppType retTy).toList ++ rest))) =
      (cc, (PP.ppRetExtAttr r).toList ++ ((PP.ppType retTy).toList ++ rest)) := by
  cases cc with
  | fastcc => rfl
  | coldcc => rfl
  | amdgpu_kernel => rfl
  | ccc =>
    simp only [beq_self_eq_true, ↓reduceIte, tl_empty, List.nil_append]
    rcases hr with rfl | rfl | rfl
    · simp only [PP.ppRetExtAttr, tl_empty, List.nil_append]
      have hchars : (PP.ppType retTy).toList = PP.typeChars retTy := by simp [PP.ppType]
      rw [hchars]
      unfold Parse.parseCallCC
      split
      · rename_i r' heq; exact False.elim (typeChars_head_ne_fastcc retTy rest r' heq)
      · rename_i r' heq; exact False.elim (typeChars_head_ne_coldcc retTy rest r' heq)
      · rename_i r' heq; exact False.elim (typeChars_head_ne_amdgpu_kernel retTy rest r' heq)
      · rfl
    · simp only [PP.ppRetExtAttr]; rw [tl_zeroextSp]
      unfold Parse.parseCallCC
      split
      · rename_i r' heq; simp at heq
      · rename_i r' heq; simp at heq
      · rename_i r' heq; simp at heq
      · rfl
    · simp only [PP.ppRetExtAttr]; rw [tl_signextSp]
      unfold Parse.parseCallCC
      split
      · rename_i r' heq; simp at heq
      · rename_i r' heq; simp at heq
      · rename_i r' heq; simp at heq
      · rfl

private theorem gepIdxs_len_le (idxs : List (IntWidth × Operand)) (rest : List Char) :
    idxs.length < ((String.join (idxs.map fun (w, op) => ", " ++ w.pp ++ " " ++ PP.ppVal op)).toList ++ rest).length + 1 := by
  induction idxs with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨w, op⟩
    simp only [List.map_cons, String.join, List.foldl_cons, String.empty_append]
    rw [str_join_append]
    simp only [str_append_toList, tl_comma, List.length_append, List.length_cons] at ih ⊢
    omega

private theorem natTail_len_le (idxs : List Nat) (rest : List Char) :
    idxs.length < ((String.join (idxs.map fun i => ", " ++ PP.ppInt i)).toList ++ rest).length + 1 := by
  induction idxs with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons, String.join, List.foldl_cons, String.empty_append]
    rw [str_join_append]
    simp only [str_append_toList, tl_comma, List.length_append, List.length_cons] at ih ⊢
    omega

private theorem maskItems_len_le (mask : List Nat) (rest : List Char) :
    mask.length < ((String.intercalate ", " (mask.map fun i => "i32 " ++ PP.ppInt i)).toList ++ '>' :: rest).length + 1 := by
  induction mask with
  | nil => simp
  | cons n ns ih =>
    cases ns with
    | nil =>
      simp only [List.map_cons, List.map_nil, str_intercalate_cons, str_append_toList, tl_i32Sp,
        List.length_append, List.length_cons, List.length_nil]
      omega
    | cons m ms =>
      simp only [List.map_cons, str_intercalate_cons, str_append_toList, tl_comma, List.length_append,
        List.length_cons] at ih ⊢
      omega

private theorem typeChars_head_not_attr (ty : LLVMType) (rest : List Char) :
    ∃ c cs, c ≠ 'z' ∧ c ≠ 's' ∧ PP.typeChars ty ++ rest = c :: cs := by
  cases ty with
  | void => exact ⟨'v', _, by decide, by decide, rfl⟩
  | int w => cases w <;> exact ⟨'i', _, by decide, by decide, rfl⟩
  | float fw =>
    cases fw with
    | f32 => exact ⟨'f', _, by decide, by decide, rfl⟩
    | f64 => exact ⟨'d', _, by decide, by decide, rfl⟩
  | ptr as =>
    cases h0 : as == 0 <;> simp [PP.typeChars, h0]
  | structFields pk fs =>
    cases pk <;> cases fs <;> simp [PP.typeChars]
  | array n et => exact ⟨'[', _, by decide, by decide, rfl⟩
  | vec n et => exact ⟨'<', _, by decide, by decide, rfl⟩

private theorem retExtAttr_parse (r : Option ParamAttr) (ty : LLVMType) (rest : List Char)
    (hr : r = none ∨ r = some .zeroext ∨ r = some .signext) :
    Parse.parseExtAttrPrefix ((PP.ppRetExtAttr r).toList ++ ((PP.ppType ty).toList ++ rest)) =
      (r, (PP.ppType ty).toList ++ rest) := by
  rcases hr with rfl | rfl | rfl
  · simp only [PP.ppRetExtAttr, tl_empty, List.nil_append]
    have hc : (PP.ppType ty).toList = PP.typeChars ty := by simp [PP.ppType]
    rw [hc]
    rcases typeChars_head_not_attr ty rest with ⟨c, cs, hz, hs, hhold⟩
    rw [hhold]
    unfold Parse.parseExtAttrPrefix
    split
    · rename_i r' heq; injection heq with h1; exact absurd h1 hz
    · rename_i r' heq; injection heq with h1; exact absurd h1 hs
    · rfl
  · simp only [PP.ppRetExtAttr]; rw [tl_zeroextSp]; rfl
  · simp only [PP.ppRetExtAttr]; rw [tl_signextSp]; rfl

private theorem parseCallRest_append (dst? : Option RegName) (retTy : LLVMType) (callee : GlobalSym)
    (args : List (LLVMType × Operand)) (cc : CallingConv) (retExtAttr : Option ParamAttr)
    (argExtAttrs : List (Option ParamAttr)) (rest : List Char)
    (hcallee : ValidIdent callee) (hargs : ∀ p ∈ args, WellFormedOp p.1 p.2)
    (hret : retExtAttr = none ∨ retExtAttr = some .zeroext ∨ retExtAttr = some .signext)
    (hes : ∀ a ∈ argExtAttrs, a = none ∨ a = some .zeroext ∨ a = some .signext)
    (hall : ¬ argExtAttrs.all (fun a => a.isNone) ∨ argExtAttrs = [])
    (hlen : argExtAttrs = [] ∨ argExtAttrs.length = args.length) :
    let ccStr := if cc == .ccc then "" else PP.ppCC cc ++ " "
    let argStr := PP.ppCallArgs args argExtAttrs
    Parse.parseCallRest dst?
      ((ccStr ++ PP.ppRetExtAttr retExtAttr ++ PP.ppType retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")").toList ++ rest) =
      some (.call dst? retTy callee args cc retExtAttr argExtAttrs, rest) := by
  intro ccStr argStr
  have h1 : (ccStr ++ PP.ppRetExtAttr retExtAttr ++ PP.ppType retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")").toList ++ rest =
      ccStr.toList ++ ((PP.ppRetExtAttr retExtAttr).toList ++ ((PP.ppType retTy).toList ++ ' ' :: '@' ::
        (callee.toList ++ '(' :: (argStr.toList ++ ')' :: rest)))) := by
    simp only [str_append_toList, List.append_assoc, tl_spAt, tl_lp, tl_rp, List.cons_append, List.nil_append]
  rw [h1]
  simp only [Parse.parseCallRest]
  rw [parseCallCC_append_retExt cc retExtAttr retTy _ hret]
  simp only []
  rw [retExtAttr_parse retExtAttr retTy _ hret]
  simp only []
  rw [parseTypeFull_append retTy _ (.spaceNeA '@' _ (by decide))]
  simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
  rw [parseIdent_append callee _ hcallee (by simp [NotIdentHead, isIdentChar])]
  simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
  simp only [argStr, PP.ppCallArgs]
  rw [callArgs_str args argExtAttrs,
    parseCallArgsAux_append args (callArgAttrs args argExtAttrs)
      (callArgAttrs_length args argExtAttrs hlen)
      (callArgAttrs_known args argExtAttrs hes) rest _
      (callArgs_len_le args (callArgAttrs args argExtAttrs)
        (callArgAttrs_length args argExtAttrs hlen) rest) hargs]
  simp only []
  rw [callArgAttrs_parse args argExtAttrs hall hlen]

private theorem intWidth_head_eq_i (w : IntWidth) : ∃ cs, w.pp.toList = 'i' :: cs := by
  cases w <;> exact ⟨_, rfl⟩

private theorem typeChars_head_ne_v (ty : LLVMType) (hne : ty ≠ .void) :
    ∃ c cs, c ≠ 'v' ∧ (PP.ppType ty).toList = c :: cs := by
  cases ty with
  | void => exact absurd rfl hne
  | int w => cases w <;> exact ⟨'i', _, by decide, rfl⟩
  | float fw => cases fw <;> exact ⟨_, _, by decide, rfl⟩
  | ptr as_ =>
    by_cases hz : as_ == 0
    · exact ⟨'p', ['t', 'r'], by decide, by simp [PP.ppType, PP.typeChars, hz]⟩
    · refine ⟨'p', 't' :: 'r' :: ' ' :: 'a' :: 'd' :: 'd' :: 'r' :: 's' :: 'p' :: 'a' :: 'c' :: 'e' :: '(' :: (TargetIR.natDigits as_ ++ [')']), by decide, ?_⟩
      simp [PP.ppType, PP.typeChars, hz]
  | structFields packed fs =>
    cases packed with
    | false =>
      cases fs with
      | nil => exact ⟨'{', [' ', '}'], by decide, rfl⟩
      | cons h t =>
        exact ⟨'{', ' ' :: (PP.typeChars h ++ PP.fieldsTailChars t ++ [' ', '}']), by decide, by simp [PP.ppType, PP.typeChars]⟩
    | true =>
      cases fs with
      | nil => exact ⟨'<', ['{', ' ', '}', '>'], by decide, rfl⟩
      | cons h t =>
        exact ⟨'<', '{' :: ' ' :: (PP.typeChars h ++ PP.fieldsTailChars t ++ [' ', '}', '>']), by decide, by simp [PP.ppType, PP.typeChars]⟩
  | array n et =>
    exact ⟨'[', TargetIR.natDigits n ++ [' ', 'x', ' '] ++ PP.typeChars et ++ [']'], by decide, by simp [PP.ppType, PP.typeChars]⟩
  | vec n et =>
    exact ⟨'<', TargetIR.natDigits n ++ [' ', 'x', ' '] ++ PP.typeChars et ++ ['>'], by decide, by simp [PP.ppType, PP.typeChars]⟩

private theorem parseBinInt_append (mk : OverflowFlags → IntWidth → Operand → Operand → LLVMInstr)
    (fl : OverflowFlags) (w : IntWidth) (aOp bOp : Operand) (rest : List Char)
    (ha : WellFormedRawOp (.int w) aOp) (hb : WellFormedRawOp (.int w) bOp)
    (hni : NotIdentHead rest) (hnd : NotDigitHead rest) :
    Parse.parseBinInt mk ((PP.ppFlags fl ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ rest) =
      some (mk fl w aOp bOp, rest) := by
  simp only [str_append_toList, List.append_assoc, tl_sp, tl_comma, List.cons_append, List.nil_append]
  simp only [Parse.parseBinInt]
  rcases intWidth_head_eq_i w with ⟨wcs, hwcs⟩
  have hfl := parseOverflowFlags_append fl (' ' :: (w.pp.toList ++ ' ' :: ((PP.ppVal aOp).toList ++ ',' :: ' ' :: ((PP.ppVal bOp).toList ++ rest)))) (fun cs h => by injection h with _ h2; rw [← h2, hwcs]; simp)
  rw [hfl]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseIntWidth_append w _ (fun c _ h => by injection h with hc; subst hc; decide)]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseOp_raw_append (.int w) aOp _ ha (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseOp_raw_append (.int w) bOp rest hb hni hnd]

private theorem parseExactBinInt_append (mk : Bool → IntWidth → Operand → Operand → LLVMInstr)
    (ex : Bool) (w : IntWidth) (aOp bOp : Operand) (rest : List Char)
    (ha : WellFormedRawOp (.int w) aOp) (hb : WellFormedRawOp (.int w) bOp)
    (hni : NotIdentHead rest) (hnd : NotDigitHead rest) :
    Parse.parseExactBinInt mk ((PP.ppExact ex ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ rest) =
      some (mk ex w aOp bOp, rest) := by
  simp only [str_append_toList, List.append_assoc, tl_sp, tl_comma, List.cons_append, List.nil_append]
  simp only [Parse.parseExactBinInt]
  rcases intWidth_head_eq_i w with ⟨wcs, hwcs⟩
  have hpe : Parse.parseExact ((PP.ppExact ex).toList ++ ' ' :: (w.pp.toList ++ ' ' :: ((PP.ppVal aOp).toList ++ ',' :: ' ' :: ((PP.ppVal bOp).toList ++ rest)))) =
      (ex, ' ' :: (w.pp.toList ++ ' ' :: ((PP.ppVal aOp).toList ++ ',' :: ' ' :: ((PP.ppVal bOp).toList ++ rest)))) := by
    rw [hwcs, List.cons_append]
    exact parseExact_append ex 'i' _ (by decide)
  rw [hpe]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseIntWidth_append w _ (fun c _ h => by injection h with hc; subst hc; decide)]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseOp_raw_append (.int w) aOp _ ha (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseOp_raw_append (.int w) bOp rest hb hni hnd]

private theorem parsePlainBinInt_append (mk : IntWidth → Operand → Operand → LLVMInstr)
    (w : IntWidth) (aOp bOp : Operand) (rest : List Char)
    (ha : WellFormedRawOp (.int w) aOp) (hb : WellFormedRawOp (.int w) bOp)
    (hni : NotIdentHead rest) (hnd : NotDigitHead rest) :
    Parse.parsePlainBinInt mk ((" " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ rest) =
      some (mk w aOp bOp, rest) := by
  simp only [str_append_toList, List.append_assoc, tl_sp, tl_comma, List.cons_append, List.nil_append]
  simp only [Parse.parsePlainBinInt]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseIntWidth_append w _ (fun c _ h => by injection h with hc; subst hc; decide)]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseOp_raw_append (.int w) aOp _ ha (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseOp_raw_append (.int w) bOp rest hb hni hnd]

private theorem ppBareVal_vec_eq {n : Nat} {w : IntWidth} {op : Operand}
    (h : VecOperandWellFormed n w op) :
    PP.ppBareVal (.vec n (.int w)) op = PP.ppVal op := by
  cases op with
  | reg _ | global _ | constZero | poison => rfl
  | aggNil => exact False.elim h
  | aggCons _ _ => exact False.elim h
  | constInt _ _ => exact False.elim h
  | constFloat _ _ => exact False.elim h
  | constNull => exact False.elim h
  | constUndef => exact False.elim h

private theorem vecOperand_toRaw {n : Nat} {w : IntWidth} {op : Operand}
    (h : VecOperandWellFormed n w op) : WellFormedRawOp (.vec n (.int w)) op := by
  cases op with
  | reg _ | global _ | constZero | poison => exact h
  | aggNil | aggCons _ _ | constInt _ _ | constFloat _ _ | constNull | constUndef => exact False.elim h

private theorem parseVecOperand_append (n : Nat) (w : IntWidth) (op : Operand) (rest : List Char)
    (hwf : VecOperandWellFormed n w op) (hni : NotIdentHead rest) (hnd : NotDigitHead rest) :
    Parse.parseVecOperand n w ((PP.ppBareVal (.vec n (.int w)) op).toList ++ rest) = some (op, rest) := by
  rw [ppBareVal_vec_eq hwf]
  show Parse.parseOp (.vec n (.int w)) ((PP.ppVal op).toList ++ rest) = some (op, rest)
  exact parseOp_raw_append (.vec n (.int w)) op rest (vecOperand_toRaw hwf) hni hnd

private theorem parseVecShiftInt_append (mk : Nat → IntWidth → Operand → Operand → LLVMInstr)
    (n : Nat) (w : IntWidth) (aOp bOp : Operand) (rest : List Char)
    (ha : VecOperandWellFormed n w aOp) (hb : VecOperandWellFormed n w bOp)
    (hni : NotIdentHead rest) (hnd : NotDigitHead rest) :
    Parse.parseVecShiftInt .add "" mk
      ((" " ++ PP.ppType (.vec n (.int w)) ++ " " ++ PP.ppBareVal (.vec n (.int w)) aOp ++ ", " ++
        PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest) =
      some (mk n w aOp bOp, rest) := by
  rw [ppBareVal_vec_eq ha, ppBareVal_vec_eq hb]
  simp only [str_append_toList, List.append_assoc, tl_sp, tl_comma, List.cons_append, List.nil_append]
  simp only [Parse.parseVecShiftInt]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rcases op_head_ne_a (.vec n (.int w)) aOp (vecOperand_toRaw ha) with ⟨c, cs, hca, hop⟩
  have hsuf : PP.ValidTypeSuffix (' ' :: ((PP.ppVal aOp).toList ++ ',' :: ' ' :: ((PP.ppVal bOp).toList ++ rest))) := by
    rw [hop, List.cons_append]; exact .spaceNeA c _ hca
  rw [parseTypeFull_append (.vec n (.int w)) _ hsuf]
  simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
  rw [show (PP.ppVal aOp).toList ++ (',' :: ' ' :: ((PP.ppVal bOp).toList ++ rest)) =
      (PP.ppBareVal (.vec n (.int w)) aOp).toList ++ (',' :: ' ' :: ((PP.ppVal bOp).toList ++ rest)) by rw [ppBareVal_vec_eq ha]]
  rw [parseVecOperand_append n w aOp _ ha (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
  simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
  rw [show (PP.ppVal bOp).toList ++ rest = (PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest by rw [ppBareVal_vec_eq hb]]
  rw [parseVecOperand_append n w bOp rest hb hni hnd]

private theorem parseFloatBin_append (mk : FloatWidth → Operand → Operand → LLVMInstr)
    (fw : FloatWidth) (aOp bOp : Operand) (rest : List Char)
    (ha : WellFormedRawOp (.float fw) aOp) (hb : WellFormedRawOp (.float fw) bOp)
    (hni : NotIdentHead rest) (hnd : NotDigitHead rest) :
    Parse.parseFloatBin mk ((" " ++ fw.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ rest) =
      some (mk fw aOp bOp, rest) := by
  simp only [str_append_toList, List.append_assoc, tl_sp, tl_comma, List.cons_append, List.nil_append]
  simp only [Parse.parseFloatBin]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseFloatWidth_append fw _]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseOp_raw_append (.float fw) aOp _ ha (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseOp_raw_append (.float fw) bOp rest hb hni hnd]

private theorem parseIntCast_append (mk : IntWidth → Operand → IntWidth → LLVMInstr)
    (sw : IntWidth) (op : Operand) (dw : IntWidth) (rest : List Char)
    (hop : WellFormedRawOp (.int sw) op)
    (hrest : ∀ c cs, rest = c :: cs → c ≠ '2' ∧ c ≠ '6') :
    Parse.parseIntCast mk ((" " ++ sw.pp ++ " " ++ PP.ppVal op ++ " to " ++ dw.pp).toList ++ rest) =
      some (mk sw op dw, rest) := by
  simp only [str_append_toList, List.append_assoc, tl_sp, tl_to, List.cons_append, List.nil_append]
  simp only [Parse.parseIntCast]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseIntWidth_append sw _ (fun c _ h => by injection h with hc; subst hc; decide)]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseOp_raw_append (.int sw) op _ hop (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseIntWidth_append dw rest hrest]

private theorem parseInstr_dst_prefix (dst : RegName) (rhs : String) (rest : List Char)
    (hdst : ValidIdent dst) :
    Parse.parseInstr (("%" ++ dst ++ " = " ++ rhs).toList ++ rest) =
      Parse.parseDstInstrRhs dst (rhs.toList ++ rest) := by
  simp only [str_append_toList, List.append_assoc, tl_pct, tl_eq, List.cons_append, List.nil_append]
  simp only [Parse.parseInstr]
  rw [parseIdent_append dst _ hdst (by simp [NotIdentHead, isIdentChar])]
  rfl

private theorem parseVolatile_before_type (vol : Bool) (ty : LLVMType) (tail : List Char) :
    Parse.parseVolatile ((PP.ppVolatile vol).toList ++ ' ' :: ((PP.ppType ty).toList ++ tail)) =
      (vol, ' ' :: ((PP.ppType ty).toList ++ tail)) := by
  cases vol with
  | true => rfl
  | false =>
    simp only [PP.ppVolatile, Bool.false_eq_true, ↓reduceIte, tl_empty, List.nil_append]
    cases ty with
    | void => rfl
    | int w => cases w <;> rfl
    | float fw => cases fw <;> rfl
    | ptr a => by_cases hz : a == 0 <;> simp [PP.ppType, PP.typeChars, hz] <;> rfl
    | structFields pk fs => cases pk <;> cases fs <;> simp [PP.ppType, PP.typeChars, Parse.parseVolatile]
    | array _ _ => simp [PP.ppType, PP.typeChars, Parse.parseVolatile]
    | vec _ _ => simp [PP.ppType, PP.typeChars, Parse.parseVolatile]


private theorem parseDst_alloca (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('a' :: 'l' :: 'l' :: 'o' :: 'c' :: 'a' :: ' ' :: cs) =
      (do let (ty, r1) ← Parse.parseTypeFull cs; let (al, r2) := Parse.parseAlign r1; some (.alloca dst ty al, r2)) := rfl
private theorem parseDst_load (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('l' :: 'o' :: 'a' :: 'd' :: cs) =
      (do let (vol, r1) := Parse.parseVolatile cs; let r2 ← Parse.parseLit [' '] r1
          let (ty, r3) ← Parse.parseTypeFull r2; let r4 ← Parse.parseLit [',', ' '] r3
          let (as_, r5) ← Parse.parsePtrAddrSpace r4; let r6 ← Parse.parseLit [' '] r5
          let (ptrOp, r7) ← Parse.parseOp (.ptr as_) r6; let (al, r8) := Parse.parseAlign r7
          some (.load dst vol ty ptrOp al as_, r8)) := rfl
private theorem parseDst_icmp (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('i' :: 'c' :: 'm' :: 'p' :: ' ' :: cs) =
      (do let (pred, r1) ← Parse.parseICmp cs; let r2 ← Parse.parseLit [' '] r1
          let (ty, r3) ← Parse.parseTypeFull r2; let r4 ← Parse.parseLit [' '] r3
          let (aOp, r5) ← Parse.parseOp ty r4; let r6 ← Parse.parseLit [',', ' '] r5
          let (bOp, r7) ← Parse.parseOp ty r6; some (.icmp dst pred ty aOp bOp, r7)) := rfl
private theorem parseDst_fcmp (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('f' :: 'c' :: 'm' :: 'p' :: ' ' :: cs) =
      (do let (pred, r1) ← Parse.parseFCmp cs; let r2 ← Parse.parseLit [' '] r1
          let (fw, r3) ← Parse.parseFloatWidth r2; let r4 ← Parse.parseLit [' '] r3
          let (aOp, r5) ← Parse.parseOp (.float fw) r4; let r6 ← Parse.parseLit [',', ' '] r5
          let (bOp, r7) ← Parse.parseOp (.float fw) r6; some (.fcmp dst pred fw aOp bOp, r7)) := rfl
private theorem parseDst_bitcast (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('b' :: 'i' :: 't' :: 'c' :: 'a' :: 's' :: 't' :: ' ' :: cs) =
      (do let ((srcTy, op), r1) ← Parse.parseTypedOp cs; let r2 ← Parse.parseLit [' ', 't', 'o', ' '] r1
          let (dstTy, r3) ← Parse.parseTypeFull r2; some (.bitcast dst srcTy op dstTy, r3)) := rfl
private theorem parseDst_inttoptr (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('i' :: 'n' :: 't' :: 't' :: 'o' :: 'p' :: 't' :: 'r' :: ' ' :: cs) =
      (do let (sw, r1) ← Parse.parseIntWidth cs; let r2 ← Parse.parseLit [' '] r1
          let (op, r3) ← Parse.parseOp (.int sw) r2; let r4 ← Parse.parseLit [' ', 't', 'o', ' '] r3
          let (as_, r5) ← Parse.parsePtrAddrSpace r4; some (.inttoptr dst sw op as_, r5)) := rfl
private theorem parseDst_ptrtoint (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('p' :: 't' :: 'r' :: 't' :: 'o' :: 'i' :: 'n' :: 't' :: ' ' :: cs) =
      (do let (as_, r1) ← Parse.parsePtrAddrSpace cs; let r2 ← Parse.parseLit [' '] r1
          let (op, r3) ← Parse.parseOp (.ptr as_) r2; let r4 ← Parse.parseLit [' ', 't', 'o', ' '] r3
          let (dw, r5) ← Parse.parseIntWidth r4; some (.ptrtoint dst as_ op dw, r5)) := rfl
private theorem parseDst_gep (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('g' :: 'e' :: 't' :: 'e' :: 'l' :: 'e' :: 'm' :: 'e' :: 'n' :: 't' :: 'p' :: 't' :: 'r' :: cs) =
      (do let (inb, r1) := match cs with | ' ' :: 'i' :: 'n' :: 'b' :: 'o' :: 'u' :: 'n' :: 'd' :: 's' :: r => (true, r) | r => (false, r)
          let r2 ← Parse.parseLit [' '] r1; let (ty, r3) ← Parse.parseTypeFull r2
          let r4 ← Parse.parseLit [',', ' '] r3; let (as_, r5) ← Parse.parsePtrAddrSpace r4
          let r6 ← Parse.parseLit [' '] r5; let (baseOp, r7) ← Parse.parseOp (.ptr as_) r6
          let (idxs, r8) ← Parse.parseGepIdxs (r7.length + 1) r7; some (.getelementptr dst inb ty baseOp idxs as_, r8)) := rfl
private theorem parseDst_select (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('s' :: 'e' :: 'l' :: 'e' :: 'c' :: 't' :: ' ' :: 'i' :: '1' :: ' ' :: cs) =
      (do let (condOp, r1) ← Parse.parseOp (.int .i1) cs; let r2 ← Parse.parseLit [',', ' '] r1
          let ((ty1, tOp), r3) ← Parse.parseTypedOp r2; let r4 ← Parse.parseLit [',', ' '] r3
          let ((ty2, eOp), r5) ← Parse.parseTypedOp r4
          if ty1 == ty2 then some (.select dst condOp ty1 tOp eOp, r5) else none) := rfl
private theorem parseDst_atomicrmw (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('a' :: 't' :: 'o' :: 'm' :: 'i' :: 'c' :: 'r' :: 'm' :: 'w' :: ' ' :: cs) =
      (do let (op, r1) ← Parse.parseRMW cs; let r2 ← Parse.parseLit [' '] r1
          let (as_, r3) ← Parse.parsePtrAddrSpace r2; let r4 ← Parse.parseLit [' '] r3
          let (ptrOp, r5) ← Parse.parseOp (.ptr as_) r4; let r6 ← Parse.parseLit [',', ' '] r5
          let ((ty, valOp), r7) ← Parse.parseTypedOp r6; let r8 ← Parse.parseLit [' '] r7
          let (ord, r9) ← Parse.parseOrdering r8; let (al, r10) := Parse.parseAlign r9
          some (.atomicrmw dst op ptrOp ty valOp ord al as_, r10)) := rfl
private theorem parseDst_insElem (dst : RegName) (n : Nat) (et : LLVMType) (vecOp : Operand) (cs r1 : List Char)
    (h : Parse.parseTypedOp cs = some ((.vec n et, vecOp), r1)) :
    Parse.parseDstInstrRhs dst ('i' :: 'n' :: 's' :: 'e' :: 'r' :: 't' :: 'e' :: 'l' :: 'e' :: 'm' :: 'e' :: 'n' :: 't' :: ' ' :: cs) =
      (do let r2 ← Parse.parseLit [',', ' '] r1; let ((ety, elemOp), r3) ← Parse.parseTypedOp r2
          if et == ety then
            let r4 ← Parse.parseLit [',', ' '] r3; let (iw, r5) ← Parse.parseIntWidth r4
            let r6 ← Parse.parseLit [' '] r5; let (idxOp, r7) ← Parse.parseOp (.int iw) r6
            some (.insertelement dst n et vecOp elemOp iw idxOp, r7)
          else none) := by
  have hs : Parse.parseDstInstrRhs dst ('i' :: 'n' :: 's' :: 'e' :: 'r' :: 't' :: 'e' :: 'l' :: 'e' :: 'm' :: 'e' :: 'n' :: 't' :: ' ' :: cs) =
      Option.bind (Parse.parseTypedOp cs) (fun x =>
        match x.1.1 with
        | .vec n et =>
          Option.bind (Parse.parseLit [',', ' '] x.2) (fun r2 =>
          Option.bind (Parse.parseTypedOp r2) (fun y =>
            if et == y.1.1 then
              Option.bind (Parse.parseLit [',', ' '] y.2) (fun r4 =>
              Option.bind (Parse.parseIntWidth r4) (fun z =>
              Option.bind (Parse.parseLit [' '] z.2) (fun r6 =>
              Option.bind (Parse.parseOp (.int z.1) r6) (fun w =>
                some (.insertelement dst n et x.1.2 y.1.2 z.1 w.1, w.2)))))
            else none))
        | _ => none) := by
    change Option.bind (Parse.parseTypedOp cs) _ = _
    cases Parse.parseTypedOp cs with
    | none => rfl
    | some p =>
      rcases p with ⟨⟨vty, vo⟩, r⟩
      cases vty <;> rfl
  rw [hs, h]; rfl

private theorem parseDst_extElem (dst : RegName) (n : Nat) (et : LLVMType) (vecOp : Operand) (cs r1 : List Char)
    (h : Parse.parseTypedOp cs = some ((.vec n et, vecOp), r1)) :
    Parse.parseDstInstrRhs dst ('e' :: 'x' :: 't' :: 'r' :: 'a' :: 'c' :: 't' :: 'e' :: 'l' :: 'e' :: 'm' :: 'e' :: 'n' :: 't' :: ' ' :: cs) =
      (do let r2 ← Parse.parseLit [',', ' '] r1; let (iw, r3) ← Parse.parseIntWidth r2
          let r4 ← Parse.parseLit [' '] r3; let (idxOp, r5) ← Parse.parseOp (.int iw) r4
          some (.extractelement dst n et vecOp iw idxOp, r5)) := by
  have hs : Parse.parseDstInstrRhs dst ('e' :: 'x' :: 't' :: 'r' :: 'a' :: 'c' :: 't' :: 'e' :: 'l' :: 'e' :: 'm' :: 'e' :: 'n' :: 't' :: ' ' :: cs) =
      Option.bind (Parse.parseTypedOp cs) (fun x =>
        match x.1.1 with
        | .vec n et =>
          Option.bind (Parse.parseLit [',', ' '] x.2) (fun r2 =>
          Option.bind (Parse.parseIntWidth r2) (fun z =>
          Option.bind (Parse.parseLit [' '] z.2) (fun r4 =>
          Option.bind (Parse.parseOp (.int z.1) r4) (fun w =>
            some (.extractelement dst n et x.1.2 z.1 w.1, w.2)))))
        | _ => none) := by
    change Option.bind (Parse.parseTypedOp cs) _ = _
    cases Parse.parseTypedOp cs with
    | none => rfl
    | some p =>
      rcases p with ⟨⟨vty, vo⟩, r⟩
      cases vty <;> rfl
  rw [hs, h]; rfl

private theorem parseDst_shuf (dst : RegName) (n m : Nat) (et : LLVMType) (aOp bOp : Operand) (cs r1 r3 : List Char)
    (ha : Parse.parseTypedOp cs = some ((.vec n et, aOp), ',' :: ' ' :: r1))
    (hb : Parse.parseTypedOp r1 = some ((.vec m et, bOp), r3)) :
    Parse.parseDstInstrRhs dst ('s' :: 'h' :: 'u' :: 'f' :: 'f' :: 'l' :: 'e' :: 'v' :: 'e' :: 'c' :: 't' :: 'o' :: 'r' :: ' ' :: cs) =
      (do let r4 ← Parse.parseLit [',', ' ', '<'] r3; let (k, r5) ← Parse.parseNat r4
          let r6 ← Parse.parseLit [' ', 'x', ' ', 'i', '3', '2', '>', ' ', '<'] r5
          let (mask, r7) ← Parse.parseMaskItems (r6.length + 1) r6
          if mask.length == k then some (.shufflevector dst n m et aOp bOp mask, r7) else none) := by
  change Option.bind (Parse.parseTypedOp cs) _ = _
  rw [ha]; simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
  rw [hb]; simp
private theorem parseDst_insVal (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('i' :: 'n' :: 's' :: 'e' :: 'r' :: 't' :: 'v' :: 'a' :: 'l' :: 'u' :: 'e' :: ' ' :: cs) =
      (do let ((ty, aggOp), r1) ← Parse.parseTypedOp cs; let r2 ← Parse.parseLit [',', ' '] r1
          let ((elemTy, elemOp), r3) ← Parse.parseTypedOp r2
          let (idxs, r4) ← Parse.parseNatTail (r3.length + 1) r3
          some (.insertvalue dst ty aggOp elemTy elemOp idxs, r4)) := rfl
private theorem parseDst_extVal (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('e' :: 'x' :: 't' :: 'r' :: 'a' :: 'c' :: 't' :: 'v' :: 'a' :: 'l' :: 'u' :: 'e' :: ' ' :: cs) =
      (do let ((ty, aggOp), r1) ← Parse.parseTypedOp cs
          let (idxs, r2) ← Parse.parseNatTail (r1.length + 1) r1
          some (.extractvalue dst ty aggOp idxs, r2)) := rfl

private theorem parseVecBinInt_none {op : VBinOp} {dst : RegName}
    {scalar : Option (LLVMInstr × List Char)} {cs : List Char} (h : scalar = none) :
    Parse.parseVecBinInt op dst scalar cs = Parse.parseVecShiftInt op dst (.vbin dst op) cs := by
  simp [Parse.parseVecBinInt, h]

private theorem vecTail_chars (n : Nat) (w : IntWidth) (aOp bOp : Operand) (rest : List Char) :
    ((" " ++ PP.ppType (.vec n (.int w)) ++ " " ++ PP.ppBareVal (.vec n (.int w)) aOp ++ ", " ++
      PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest) =
      ' ' :: '<' :: TargetIR.natDigits n ++ ' ' :: 'x' :: ' ' :: PP.typeChars (.int w) ++
      '>' :: ' ' :: (PP.ppBareVal (.vec n (.int w)) aOp).toList ++
      ',' :: ' ' :: (PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest := by
  simp [PP.ppType, PP.typeChars, str_append_toList, tl_sp, tl_comma, List.append_assoc]

private theorem parseIntWidth_none_lt (rest : List Char) :
    Parse.parseIntWidth ('<' :: rest) = none := rfl

private theorem parseBinInt_none_vec
    (mk : OverflowFlags → IntWidth → Operand → Operand → LLVMInstr)
    (n : Nat) (w : IntWidth) (aOp bOp : Operand) (rest : List Char) :
    Parse.parseBinInt mk
      ((" " ++ PP.ppType (.vec n (.int w)) ++ " " ++ PP.ppBareVal (.vec n (.int w)) aOp ++ ", " ++
        PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest) = none := by
  rw [vecTail_chars n w aOp bOp rest]
  simp only [Parse.parseBinInt]
  have hfl : Parse.parseOverflowFlags (' ' :: '<' :: TargetIR.natDigits n ++ ' ' :: 'x' :: ' ' ::
      PP.typeChars (.int w) ++ '>' :: ' ' :: (PP.ppBareVal (.vec n (.int w)) aOp).toList ++
      ',' :: ' ' :: (PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest) =
    (.none, ' ' :: '<' :: TargetIR.natDigits n ++ ' ' :: 'x' :: ' ' :: PP.typeChars (.int w) ++
      '>' :: ' ' :: (PP.ppBareVal (.vec n (.int w)) aOp).toList ++
      ',' :: ' ' :: (PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest) := rfl
  rw [hfl]
  simp [Parse.parseLit, parseIntWidth_none_lt]

private theorem parsePlainBinInt_none_vec
    (mk : IntWidth → Operand → Operand → LLVMInstr)
    (n : Nat) (w : IntWidth) (aOp bOp : Operand) (rest : List Char) :
    Parse.parsePlainBinInt mk
      ((" " ++ PP.ppType (.vec n (.int w)) ++ " " ++ PP.ppBareVal (.vec n (.int w)) aOp ++ ", " ++
        PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest) = none := by
  rw [vecTail_chars n w aOp bOp rest]
  simp [Parse.parsePlainBinInt, Parse.parseLit, parseIntWidth_none_lt]

private theorem parseExactBinInt_none_vec
    (mk : Bool → IntWidth → Operand → Operand → LLVMInstr)
    (n : Nat) (w : IntWidth) (aOp bOp : Operand) (rest : List Char) :
    Parse.parseExactBinInt mk
      ((" " ++ PP.ppType (.vec n (.int w)) ++ " " ++ PP.ppBareVal (.vec n (.int w)) aOp ++ ", " ++
        PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest) = none := by
  rw [vecTail_chars n w aOp bOp rest]
  simp only [Parse.parseExactBinInt]
  have hex : Parse.parseExact (' ' :: '<' :: TargetIR.natDigits n ++ ' ' :: 'x' :: ' ' ::
      PP.typeChars (.int w) ++ '>' :: ' ' :: (PP.ppBareVal (.vec n (.int w)) aOp).toList ++
      ',' :: ' ' :: (PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest) =
    (false, ' ' :: '<' :: TargetIR.natDigits n ++ ' ' :: 'x' :: ' ' :: PP.typeChars (.int w) ++
      '>' :: ' ' :: (PP.ppBareVal (.vec n (.int w)) aOp).toList ++
      ',' :: ' ' :: (PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest) := rfl
  rw [hex]
  simp [Parse.parseLit, parseIntWidth_none_lt]

private theorem parseDst_vbin_add (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('a' :: 'd' :: 'd' :: cs) =
      Parse.parseVecBinInt .add dst (Parse.parseBinInt (.add dst) cs) cs := rfl
private theorem parseDst_vbin_sub (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('s' :: 'u' :: 'b' :: cs) =
      Parse.parseVecBinInt .sub dst (Parse.parseBinInt (.sub dst) cs) cs := rfl
private theorem parseDst_vbin_mul (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('m' :: 'u' :: 'l' :: cs) =
      Parse.parseVecBinInt .mul dst (Parse.parseBinInt (.mul dst) cs) cs := rfl
private theorem parseDst_vbin_and (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('a' :: 'n' :: 'd' :: cs) =
      Parse.parseVecBinInt .and_ dst (Parse.parsePlainBinInt (.and_ dst) cs) cs := rfl
private theorem parseDst_vbin_or (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('o' :: 'r' :: cs) =
      Parse.parseVecBinInt .or_ dst (Parse.parsePlainBinInt (.or_ dst) cs) cs := rfl
private theorem parseDst_vbin_xor (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('x' :: 'o' :: 'r' :: cs) =
      Parse.parseVecBinInt .xor dst (Parse.parsePlainBinInt (.xor dst) cs) cs := rfl
private theorem parseDst_vbin_shl (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('s' :: 'h' :: 'l' :: cs) =
      Parse.parseVecBinInt .shl dst (Parse.parseBinInt (.shl dst) cs) cs := rfl
private theorem parseDst_vbin_lshr (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('l' :: 's' :: 'h' :: 'r' :: cs) =
      Parse.parseVecBinInt .lshr dst (Parse.parseExactBinInt (.lshr dst) cs) cs := rfl
private theorem parseDst_vbin_ashr (dst : RegName) (cs : List Char) :
    Parse.parseDstInstrRhs dst ('a' :: 's' :: 'h' :: 'r' :: cs) =
      Parse.parseVecBinInt .ashr dst (Parse.parseExactBinInt (.ashr dst) cs) cs := rfl

private theorem parseDst_vbin_tail (op : VBinOp) (dst : RegName) (mnem : List Char)
    (scalar : List Char → Option (LLVMInstr × List Char))
    (n : Nat) (w : IntWidth) (aOp bOp : Operand) (rest : List Char)
    (hmnem : (PP.ppVBinOp op).toList = mnem)
    (hdst_parse : ∀ cs, Parse.parseDstInstrRhs dst (mnem ++ cs) =
      Parse.parseVecBinInt op dst (scalar cs) cs)
    (hscalar_none : scalar ((" " ++ PP.ppType (.vec n (.int w)) ++ " " ++
        PP.ppBareVal (.vec n (.int w)) aOp ++ ", " ++ PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest) = none)
    (ha : VecOperandWellFormed n w aOp) (hb : VecOperandWellFormed n w bOp)
    (hni : NotIdentHead rest) (hnd : NotDigitHead rest) :
    Parse.parseDstInstrRhs dst ((PP.ppVBinOp op).toList ++
      ((" " ++ PP.ppType (.vec n (.int w)) ++ " " ++ PP.ppBareVal (.vec n (.int w)) aOp ++ ", " ++
        PP.ppBareVal (.vec n (.int w)) bOp).toList ++ rest)) =
      some (.vbin dst op n w aOp bOp, rest) := by
  rw [hmnem, hdst_parse, parseVecBinInt_none hscalar_none]
  exact parseVecShiftInt_append (.vbin dst op) n w aOp bOp rest ha hb hni hnd

private theorem parseInstr_vbin_append (op : VBinOp) (dst : RegName) (n : Nat) (w : IntWidth)
    (aOp bOp : Operand) (rest : List Char) (hdst : ValidIdent dst)
    (hparse : Parse.parseDstInstrRhs dst ((PP.ppVBinOp op).toList ++
      ((" " ++ PP.ppType (.vec n (.int w)) ++ " " ++ PP.ppBareVal (.vec n (.int w)) aOp ++ ", " ++
        PP.ppBareVal (.vec n (.int w)) bOp).toList ++ '\n' :: rest)) =
      some (.vbin dst op n w aOp bOp, '\n' :: rest)) :
    Parse.parseInstr ((PP.ppInstr (.vbin dst op n w aOp bOp)).toList ++ '\n' :: rest) =
      some (.vbin dst op n w aOp bOp, '\n' :: rest) := by
  have h1 : PP.ppInstr (.vbin dst op n w aOp bOp) =
      "%" ++ dst ++ " = " ++ (PP.ppVBinOp op ++ (" " ++ PP.ppType (.vec n (.int w)) ++ " " ++
        PP.ppBareVal (.vec n (.int w)) aOp ++ ", " ++ PP.ppBareVal (.vec n (.int w)) bOp)) := by
    simp only [PP.ppInstr, String.append_assoc]
  rw [h1, parseInstr_dst_prefix dst _ _ hdst, str_append_toList, List.append_assoc]
  exact hparse

private theorem parseInstr_append (ins : LLVMInstr) (rest : List Char)
    (hwf : WellFormedInstr ins) :
    Parse.parseInstr ((PP.ppInstr ins).toList ++ '\n' :: rest) = some (ins, '\n' :: rest) := by
  have hniNL : NotIdentHead ('\n' :: rest) := by simp [NotIdentHead, isIdentChar]
  have hndNL : NotDigitHead ('\n' :: rest) := by simp [NotDigitHead, isDigitChar]
  have hncNL : NotCommaHead ('\n' :: rest) := by simp [NotCommaHead]
  have hne26NL : ∀ c cs, '\n' :: rest = c :: cs → c ≠ '2' ∧ c ≠ '6' := by
    intro c _ h; injection h with hc; subst hc; decide
  cases ins with
  | alloca dst ty align =>
    rcases hwf with ⟨hdst, hal⟩
    have h1 : PP.ppInstr (.alloca dst ty align) = "%" ++ dst ++ " = " ++ ("alloca " ++ PP.ppType ty ++ PP.ppAlign align) := by
      simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("alloca " ++ PP.ppType ty ++ PP.ppAlign align).toList ++ '\n' :: rest =
        'a' :: 'l' :: 'l' :: 'o' :: 'c' :: 'a' :: ' ' :: ((PP.ppType ty).toList ++ ((PP.ppAlign align).toList ++ '\n' :: rest)) := by
      simp only [str_append_toList, List.append_assoc, tl_alloca, tl_extVal, tl_call, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_alloca]
    have hsuf : PP.ValidTypeSuffix ((PP.ppAlign align).toList ++ '\n' :: rest) := by
      by_cases hcond : (align != 0 && isPow2 align) = true
      · simp [PP.ppAlign, hcond, str_append_toList, tl_align]; exact .comma _
      · simp [PP.ppAlign, hcond, tl_empty]; exact .newline rest
    rw [parseTypeFull_append ty _ hsuf]
    simp only [Bind.bind, Option.bind]
    rw [parseAlign_append align ('\n' :: rest) hal hndNL hncNL]
  | load dst vol ty ptrOp align as_ =>
    rcases hwf with ⟨hdst, hptr, hal⟩
    have h1 : PP.ppInstr (.load dst vol ty ptrOp align as_) =
        "%" ++ dst ++ " = " ++ ("load" ++ PP.ppVolatile vol ++ " " ++ PP.ppType ty ++ ", " ++ PP.ppPtr as_ ++ " " ++ PP.ppVal ptrOp ++ PP.ppAlign align) := by
      simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("load" ++ PP.ppVolatile vol ++ " " ++ PP.ppType ty ++ ", " ++ PP.ppPtr as_ ++ " " ++ PP.ppVal ptrOp ++ PP.ppAlign align).toList ++ '\n' :: rest =
        'l' :: 'o' :: 'a' :: 'd' :: ((PP.ppVolatile vol).toList ++ ' ' :: ((PP.ppType ty).toList ++ ',' :: ' ' :: ((PP.ppPtr as_).toList ++ ' ' :: ((PP.ppVal ptrOp).toList ++ ((PP.ppAlign align).toList ++ '\n' :: rest))))) := by
      simp only [str_append_toList, List.append_assoc, tl_load, tl_icmp, tl_fcmp, tl_atomicrmw, tl_insElem, tl_extElem, tl_sp, tl_comma, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_load]
    rw [parseVolatile_before_type vol ty _]
    simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    rw [parseTypeFull_append ty _ (.comma _)]
    simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    rcases op_head_ne_a (.ptr as_) ptrOp hptr with ⟨c, cs, hca, hop⟩
    have hpsuf : PP.ValidTypeSuffix (' ' :: ((PP.ppVal ptrOp).toList ++ ((PP.ppAlign align).toList ++ '\n' :: rest))) := by
      rw [hop, List.cons_append]; exact .spaceNeA c _ hca
    rw [parsePtrAddrSpace_append as_ _ hpsuf]
    simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    have hrestOp : NotIdentHead ((PP.ppAlign align).toList ++ '\n' :: rest) ∧
                   NotDigitHead ((PP.ppAlign align).toList ++ '\n' :: rest) := by
      by_cases hcond : (align != 0 && isPow2 align) = true
      · simp [PP.ppAlign, hcond, str_append_toList, tl_align, NotIdentHead, NotDigitHead, isIdentChar, isDigitChar]
      · simp [PP.ppAlign, hcond, tl_empty, hniNL, hndNL]
    rw [parseOp_raw_append (.ptr as_) ptrOp _ hptr hrestOp.1 hrestOp.2]
    simp only [Bind.bind, Option.bind]
    rw [parseAlign_append align ('\n' :: rest) hal hndNL hncNL]
  | store vol ty valOp ptrOp align as_ =>
    rcases hwf with ⟨hval, hptr, hal⟩
    have h2 : (PP.ppInstr (.store vol ty valOp ptrOp align as_)).toList ++ '\n' :: rest =
        's' :: 't' :: 'o' :: 'r' :: 'e' :: ((PP.ppVolatile vol).toList ++ ' ' :: ((PP.ppType ty).toList ++ ' ' :: ((PP.ppBareVal ty valOp).toList ++ ',' :: ' ' :: ((PP.ppPtr as_).toList ++ ' ' :: ((PP.ppVal ptrOp).toList ++ ((PP.ppAlign align).toList ++ '\n' :: rest)))))) := by
      simp only [PP.ppInstr, PP.ppTypedOperand, str_append_toList, List.append_assoc, tl_store, tl_sp, tl_comma, List.cons_append, List.nil_append]
    rw [h2]
    simp only [Parse.parseInstr]
    rw [parseVolatile_before_type vol ty _]
    simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    have hreT : (PP.ppType ty).toList ++ ' ' :: ((PP.ppBareVal ty valOp).toList ++ ',' :: ' ' :: ((PP.ppPtr as_).toList ++ ' ' :: ((PP.ppVal ptrOp).toList ++ ((PP.ppAlign align).toList ++ '\n' :: rest)))) =
        (PP.ppTypedOperand ty valOp).toList ++ ',' :: ' ' :: ((PP.ppPtr as_).toList ++ ' ' :: ((PP.ppVal ptrOp).toList ++ ((PP.ppAlign align).toList ++ '\n' :: rest))) := by
      simp [PP.ppTypedOperand, str_append_toList, List.append_assoc, tl_sp]
    rw [hreT, parseTypedOp_append ty valOp _ hval (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    rcases op_head_ne_a (.ptr as_) ptrOp hptr with ⟨c, cs, hca, hop⟩
    have hpsuf : PP.ValidTypeSuffix (' ' :: ((PP.ppVal ptrOp).toList ++ ((PP.ppAlign align).toList ++ '\n' :: rest))) := by
      rw [hop, List.cons_append]; exact .spaceNeA c _ hca
    rw [parsePtrAddrSpace_append as_ _ hpsuf]
    simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    have hrestOp : NotIdentHead ((PP.ppAlign align).toList ++ '\n' :: rest) ∧
                   NotDigitHead ((PP.ppAlign align).toList ++ '\n' :: rest) := by
      by_cases hcond : (align != 0 && isPow2 align) = true
      · simp [PP.ppAlign, hcond, str_append_toList, tl_align, NotIdentHead, NotDigitHead, isIdentChar, isDigitChar]
      · simp [PP.ppAlign, hcond, tl_empty, hniNL, hndNL]
    rw [parseOp_raw_append (.ptr as_) ptrOp _ hptr hrestOp.1 hrestOp.2]
    simp only [Bind.bind, Option.bind]
    rw [parseAlign_append align ('\n' :: rest) hal hndNL hncNL]
  | add dst fl w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.add dst fl w aOp bOp) = "%" ++ dst ++ " = " ++ ("add" ++ (PP.ppFlags fl ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('a' :: 'd' :: 'd' :: ((PP.ppFlags fl ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    rw [parseDst_vbin_add]
    rw [parseBinInt_append (.add dst) fl w aOp bOp ('\n' :: rest) ha hb hniNL hndNL]
    rfl
  | sub dst fl w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.sub dst fl w aOp bOp) = "%" ++ dst ++ " = " ++ ("sub" ++ (PP.ppFlags fl ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('s' :: 'u' :: 'b' :: ((PP.ppFlags fl ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    rw [parseDst_vbin_sub]
    rw [parseBinInt_append (.sub dst) fl w aOp bOp ('\n' :: rest) ha hb hniNL hndNL]
    rfl
  | mul dst fl w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.mul dst fl w aOp bOp) = "%" ++ dst ++ " = " ++ ("mul" ++ (PP.ppFlags fl ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('m' :: 'u' :: 'l' :: ((PP.ppFlags fl ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    rw [parseDst_vbin_mul]
    rw [parseBinInt_append (.mul dst) fl w aOp bOp ('\n' :: rest) ha hb hniNL hndNL]
    rfl
  | shl dst fl w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.shl dst fl w aOp bOp) = "%" ++ dst ++ " = " ++ ("shl" ++ (PP.ppFlags fl ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('s' :: 'h' :: 'l' :: ((PP.ppFlags fl ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    rw [parseDst_vbin_shl]
    rw [parseBinInt_append (.shl dst) fl w aOp bOp ('\n' :: rest) ha hb hniNL hndNL]
    rfl
  | udiv dst ex w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.udiv dst ex w aOp bOp) = "%" ++ dst ++ " = " ++ ("udiv" ++ (PP.ppExact ex ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('u' :: 'd' :: 'i' :: 'v' :: ((PP.ppExact ex ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    exact parseExactBinInt_append (.udiv dst) ex w aOp bOp ('\n' :: rest) ha hb hniNL hndNL
  | sdiv dst ex w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.sdiv dst ex w aOp bOp) = "%" ++ dst ++ " = " ++ ("sdiv" ++ (PP.ppExact ex ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('s' :: 'd' :: 'i' :: 'v' :: ((PP.ppExact ex ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    exact parseExactBinInt_append (.sdiv dst) ex w aOp bOp ('\n' :: rest) ha hb hniNL hndNL
  | lshr dst ex w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.lshr dst ex w aOp bOp) = "%" ++ dst ++ " = " ++ ("lshr" ++ (PP.ppExact ex ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('l' :: 's' :: 'h' :: 'r' :: ((PP.ppExact ex ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    rw [parseDst_vbin_lshr]
    rw [parseExactBinInt_append (.lshr dst) ex w aOp bOp ('\n' :: rest) ha hb hniNL hndNL]
    rfl
  | ashr dst ex w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.ashr dst ex w aOp bOp) = "%" ++ dst ++ " = " ++ ("ashr" ++ (PP.ppExact ex ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('a' :: 's' :: 'h' :: 'r' :: ((PP.ppExact ex ++ " " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    rw [parseDst_vbin_ashr]
    rw [parseExactBinInt_append (.ashr dst) ex w aOp bOp ('\n' :: rest) ha hb hniNL hndNL]
    rfl
  | urem dst w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.urem dst w aOp bOp) = "%" ++ dst ++ " = " ++ ("urem" ++ (" " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('u' :: 'r' :: 'e' :: 'm' :: ((" " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    exact parsePlainBinInt_append (.urem dst) w aOp bOp ('\n' :: rest) ha hb hniNL hndNL
  | srem dst w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.srem dst w aOp bOp) = "%" ++ dst ++ " = " ++ ("srem" ++ (" " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('s' :: 'r' :: 'e' :: 'm' :: ((" " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    exact parsePlainBinInt_append (.srem dst) w aOp bOp ('\n' :: rest) ha hb hniNL hndNL
  | and_ dst w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.and_ dst w aOp bOp) = "%" ++ dst ++ " = " ++ ("and" ++ (" " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('a' :: 'n' :: 'd' :: ((" " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    rw [parseDst_vbin_and]
    rw [parsePlainBinInt_append (.and_ dst) w aOp bOp ('\n' :: rest) ha hb hniNL hndNL]
    rfl
  | or_ dst w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.or_ dst w aOp bOp) = "%" ++ dst ++ " = " ++ ("or" ++ (" " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('o' :: 'r' :: ((" " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    rw [parseDst_vbin_or]
    rw [parsePlainBinInt_append (.or_ dst) w aOp bOp ('\n' :: rest) ha hb hniNL hndNL]
    rfl
  | xor dst w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.xor dst w aOp bOp) = "%" ++ dst ++ " = " ++ ("xor" ++ (" " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('x' :: 'o' :: 'r' :: ((" " ++ w.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    rw [parseDst_vbin_xor]
    rw [parsePlainBinInt_append (.xor dst) w aOp bOp ('\n' :: rest) ha hb hniNL hndNL]
    rfl
  | icmp dst pred ty aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.icmp dst pred ty aOp bOp) = "%" ++ dst ++ " = " ++ ("icmp " ++ PP.ppICmp pred ++ " " ++ PP.ppType ty ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("icmp " ++ PP.ppICmp pred ++ " " ++ PP.ppType ty ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest =
        'i' :: 'c' :: 'm' :: 'p' :: ' ' :: ((PP.ppICmp pred).toList ++ ' ' :: ((PP.ppType ty).toList ++ ' ' :: ((PP.ppVal aOp).toList ++ ',' :: ' ' :: ((PP.ppVal bOp).toList ++ '\n' :: rest)))) := by
      simp only [str_append_toList, List.append_assoc, tl_load, tl_icmp, tl_fcmp, tl_atomicrmw, tl_insElem, tl_extElem, tl_sp, tl_comma, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_icmp]
    rw [parseICmp_append pred _]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rcases op_head_ne_a ty aOp ha with ⟨c, cs, hca, hop⟩
    have hsuf : PP.ValidTypeSuffix (' ' :: ((PP.ppVal aOp).toList ++ ',' :: ' ' :: ((PP.ppVal bOp).toList ++ '\n' :: rest))) := by
      rw [hop, List.cons_append]; exact .spaceNeA c _ hca
    rw [parseTypeFull_append ty _ hsuf]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseOp_raw_append ty aOp _ ha (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseOp_raw_append ty bOp ('\n' :: rest) hb hniNL hndNL]
  | fadd dst fw aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.fadd dst fw aOp bOp) = "%" ++ dst ++ " = " ++ ("fadd" ++ (" " ++ fw.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('f' :: 'a' :: 'd' :: 'd' :: ((" " ++ fw.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    exact parseFloatBin_append (.fadd dst) fw aOp bOp ('\n' :: rest) ha hb hniNL hndNL
  | fsub dst fw aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.fsub dst fw aOp bOp) = "%" ++ dst ++ " = " ++ ("fsub" ++ (" " ++ fw.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('f' :: 's' :: 'u' :: 'b' :: ((" " ++ fw.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    exact parseFloatBin_append (.fsub dst) fw aOp bOp ('\n' :: rest) ha hb hniNL hndNL
  | fmul dst fw aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.fmul dst fw aOp bOp) = "%" ++ dst ++ " = " ++ ("fmul" ++ (" " ++ fw.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('f' :: 'm' :: 'u' :: 'l' :: ((" " ++ fw.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    exact parseFloatBin_append (.fmul dst) fw aOp bOp ('\n' :: rest) ha hb hniNL hndNL
  | fdiv dst fw aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.fdiv dst fw aOp bOp) = "%" ++ dst ++ " = " ++ ("fdiv" ++ (" " ++ fw.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('f' :: 'd' :: 'i' :: 'v' :: ((" " ++ fw.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest)) = _
    exact parseFloatBin_append (.fdiv dst) fw aOp bOp ('\n' :: rest) ha hb hniNL hndNL
  | fcmp dst pred fw aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    have h1 : PP.ppInstr (.fcmp dst pred fw aOp bOp) = "%" ++ dst ++ " = " ++ ("fcmp " ++ PP.ppFCmp pred ++ " " ++ fw.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("fcmp " ++ PP.ppFCmp pred ++ " " ++ fw.pp ++ " " ++ PP.ppVal aOp ++ ", " ++ PP.ppVal bOp).toList ++ '\n' :: rest =
        'f' :: 'c' :: 'm' :: 'p' :: ' ' :: ((PP.ppFCmp pred).toList ++ ' ' :: (fw.pp.toList ++ ' ' :: ((PP.ppVal aOp).toList ++ ',' :: ' ' :: ((PP.ppVal bOp).toList ++ '\n' :: rest)))) := by
      simp only [str_append_toList, List.append_assoc, tl_load, tl_icmp, tl_fcmp, tl_atomicrmw, tl_insElem, tl_extElem, tl_sp, tl_comma, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_fcmp]
    rw [parseFCmp_append pred _]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseFloatWidth_append fw _]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseOp_raw_append (.float fw) aOp _ ha (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseOp_raw_append (.float fw) bOp ('\n' :: rest) hb hniNL hndNL]
  | zext dst sw op dw =>
    rcases hwf with ⟨hdst, hop⟩
    have h1 : PP.ppInstr (.zext dst sw op dw) = "%" ++ dst ++ " = " ++ ("zext" ++ (" " ++ sw.pp ++ " " ++ PP.ppVal op ++ " to " ++ dw.pp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('z' :: 'e' :: 'x' :: 't' :: ((" " ++ sw.pp ++ " " ++ PP.ppVal op ++ " to " ++ dw.pp).toList ++ '\n' :: rest)) = _
    exact parseIntCast_append (.zext dst) sw op dw ('\n' :: rest) hop hne26NL
  | sext dst sw op dw =>
    rcases hwf with ⟨hdst, hop⟩
    have h1 : PP.ppInstr (.sext dst sw op dw) = "%" ++ dst ++ " = " ++ ("sext" ++ (" " ++ sw.pp ++ " " ++ PP.ppVal op ++ " to " ++ dw.pp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('s' :: 'e' :: 'x' :: 't' :: ((" " ++ sw.pp ++ " " ++ PP.ppVal op ++ " to " ++ dw.pp).toList ++ '\n' :: rest)) = _
    exact parseIntCast_append (.sext dst) sw op dw ('\n' :: rest) hop hne26NL
  | trunc dst sw op dw =>
    rcases hwf with ⟨hdst, hop⟩
    have h1 : PP.ppInstr (.trunc dst sw op dw) = "%" ++ dst ++ " = " ++ ("trunc" ++ (" " ++ sw.pp ++ " " ++ PP.ppVal op ++ " to " ++ dw.pp)) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    rw [str_append_toList, List.append_assoc]
    change Parse.parseDstInstrRhs dst ('t' :: 'r' :: 'u' :: 'n' :: 'c' :: ((" " ++ sw.pp ++ " " ++ PP.ppVal op ++ " to " ++ dw.pp).toList ++ '\n' :: rest)) = _
    exact parseIntCast_append (.trunc dst) sw op dw ('\n' :: rest) hop hne26NL
  | bitcast dst srcTy op dstTy =>
    rcases hwf with ⟨hdst, hop⟩
    have h1 : PP.ppInstr (.bitcast dst srcTy op dstTy) = "%" ++ dst ++ " = " ++ ("bitcast " ++ PP.ppTypedOperand srcTy op ++ " to " ++ PP.ppType dstTy) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("bitcast " ++ PP.ppTypedOperand srcTy op ++ " to " ++ PP.ppType dstTy).toList ++ '\n' :: rest =
        'b' :: 'i' :: 't' :: 'c' :: 'a' :: 's' :: 't' :: ' ' :: ((PP.ppTypedOperand srcTy op).toList ++ ' ' :: 't' :: 'o' :: ' ' :: ((PP.ppType dstTy).toList ++ '\n' :: rest)) := by
      simp only [str_append_toList, List.append_assoc, tl_bitcast, tl_to, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_bitcast]
    rw [parseTypedOp_append srcTy op _ hop (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseTypeFull_append dstTy ('\n' :: rest) (.newline rest)]
  | inttoptr dst sw op as_ =>
    rcases hwf with ⟨hdst, hop⟩
    have h1 : PP.ppInstr (.inttoptr dst sw op as_) = "%" ++ dst ++ " = " ++ ("inttoptr " ++ sw.pp ++ " " ++ PP.ppVal op ++ " to " ++ PP.ppPtr as_) := by simp only [PP.ppInstr, PP.ppPtr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("inttoptr " ++ sw.pp ++ " " ++ PP.ppVal op ++ " to " ++ PP.ppPtr as_).toList ++ '\n' :: rest =
        'i' :: 'n' :: 't' :: 't' :: 'o' :: 'p' :: 't' :: 'r' :: ' ' :: (sw.pp.toList ++ ' ' :: ((PP.ppVal op).toList ++ ' ' :: 't' :: 'o' :: ' ' :: ((PP.ppPtr as_).toList ++ '\n' :: rest))) := by
      simp only [str_append_toList, List.append_assoc, tl_inttoptr, tl_ptrtoint, tl_sp, tl_to, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_inttoptr]
    rw [parseIntWidth_append sw _ (fun c _ h => by injection h with hc; subst hc; decide)]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseOp_raw_append (.int sw) op _ hop (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parsePtrAddrSpace_append as_ ('\n' :: rest) (.newline rest)]
  | ptrtoint dst as_ op dw =>
    rcases hwf with ⟨hdst, hop⟩
    have h1 : PP.ppInstr (.ptrtoint dst as_ op dw) = "%" ++ dst ++ " = " ++ ("ptrtoint " ++ PP.ppPtr as_ ++ " " ++ PP.ppVal op ++ " to " ++ dw.pp) := by simp only [PP.ppInstr, PP.ppPtr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("ptrtoint " ++ PP.ppPtr as_ ++ " " ++ PP.ppVal op ++ " to " ++ dw.pp).toList ++ '\n' :: rest =
        'p' :: 't' :: 'r' :: 't' :: 'o' :: 'i' :: 'n' :: 't' :: ' ' :: ((PP.ppPtr as_).toList ++ ' ' :: ((PP.ppVal op).toList ++ ' ' :: 't' :: 'o' :: ' ' :: (dw.pp.toList ++ '\n' :: rest))) := by
      simp only [str_append_toList, List.append_assoc, tl_inttoptr, tl_ptrtoint, tl_sp, tl_to, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_ptrtoint]
    rcases op_head_ne_a (.ptr as_) op hop with ⟨c, cs, hca, hopc⟩
    have hpsuf : PP.ValidTypeSuffix (' ' :: ((PP.ppVal op).toList ++ ' ' :: 't' :: 'o' :: ' ' :: (dw.pp.toList ++ '\n' :: rest))) := by
      rw [hopc, List.cons_append]; exact .spaceNeA c _ hca
    rw [parsePtrAddrSpace_append as_ _ hpsuf]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseOp_raw_append (.ptr as_) op _ hop (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseIntWidth_append dw ('\n' :: rest) hne26NL]
  | getelementptr dst inb ty baseOp idxs as_ =>
    rcases hwf with ⟨hdst, hbase, hidxs⟩
    have h1 : PP.ppInstr (.getelementptr dst inb ty baseOp idxs as_) = "%" ++ dst ++ " = " ++ PP.ppGEP inb ty baseOp idxs as_ := by simp [PP.ppInstr, String.append_assoc]
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : (PP.ppGEP inb ty baseOp idxs as_).toList ++ '\n' :: rest =
        'g' :: 'e' :: 't' :: 'e' :: 'l' :: 'e' :: 'm' :: 'e' :: 'n' :: 't' :: 'p' :: 't' :: 'r' ::
          ((if inb then " inbounds" else "").toList ++ ' ' :: ((PP.ppType ty).toList ++ ',' :: ' ' :: ((PP.ppPtr as_).toList ++ ' ' :: ((PP.ppVal baseOp).toList ++ ((String.join (idxs.map fun x => ", " ++ x.1.pp ++ " " ++ PP.ppVal x.2)).toList ++ '\n' :: rest))))) := by
      simp only [PP.ppGEP, str_append_toList, List.append_assoc, tl_gep, tl_sp, tl_comma, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_gep]
    have hinb : (match (if inb then " inbounds" else "").toList ++ ' ' :: ((PP.ppType ty).toList ++ ',' :: ' ' :: ((PP.ppPtr as_).toList ++ ' ' :: ((PP.ppVal baseOp).toList ++ ((String.join (idxs.map fun x => ", " ++ x.1.pp ++ " " ++ PP.ppVal x.2)).toList ++ '\n' :: rest)))) with
        | ' ' :: 'i' :: 'n' :: 'b' :: 'o' :: 'u' :: 'n' :: 'd' :: 's' :: r => (true, r)
        | r => (false, r)) =
        (inb, ' ' :: ((PP.ppType ty).toList ++ ',' :: ' ' :: ((PP.ppPtr as_).toList ++ ' ' :: ((PP.ppVal baseOp).toList ++ ((String.join (idxs.map fun x => ", " ++ x.1.pp ++ " " ++ PP.ppVal x.2)).toList ++ '\n' :: rest))))) := by
      cases inb with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, tl_empty, List.nil_append]
        cases ty with
        | void => rfl
        | int w => cases w <;> rfl
        | float fw => cases fw <;> rfl
        | ptr a => by_cases hz : a == 0 <;> simp [PP.ppType, PP.typeChars, hz]
        | structFields pk fs => cases pk <;> cases fs <;> simp [PP.ppType, PP.typeChars]
        | array _ _ => simp [PP.ppType, PP.typeChars]
        | vec _ _ => simp [PP.ppType, PP.typeChars]
    rw [hinb]
    simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    rw [parseTypeFull_append ty _ (.comma _)]
    simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    rcases op_head_ne_a (.ptr as_) baseOp hbase with ⟨c, cs, hca, hopc⟩
    have hpsuf : PP.ValidTypeSuffix (' ' :: ((PP.ppVal baseOp).toList ++ ((String.join (idxs.map fun x => ", " ++ x.1.pp ++ " " ++ PP.ppVal x.2)).toList ++ '\n' :: rest))) := by
      rw [hopc, List.cons_append]; exact .spaceNeA c _ hca
    rw [parsePtrAddrSpace_append as_ _ hpsuf]
    simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    have htail : NotIdentHead ((String.join (idxs.map fun x => ", " ++ x.1.pp ++ " " ++ PP.ppVal x.2)).toList ++ '\n' :: rest) ∧
                 NotDigitHead ((String.join (idxs.map fun x => ", " ++ x.1.pp ++ " " ++ PP.ppVal x.2)).toList ++ '\n' :: rest) := by
      cases idxs with
      | nil => exact ⟨hniNL, hndNL⟩
      | cons q qs =>
        rw [List.map_cons, String.join, List.foldl_cons, String.empty_append, str_join_append]
        simp [str_append_toList, tl_comma, NotIdentHead, NotDigitHead, isIdentChar, isDigitChar]
    rw [parseOp_raw_append (.ptr as_) baseOp _ hbase htail.1 htail.2]
    simp only [Bind.bind, Option.bind]
    rw [parseGepIdxs_append idxs ('\n' :: rest) _ (gepIdxs_len_le idxs ('\n' :: rest)) hidxs hncNL hniNL hndNL]
  | select dst condOp ty tOp eOp =>
    rcases hwf with ⟨hdst, hcond, ht, he⟩
    have h1 : PP.ppInstr (.select dst condOp ty tOp eOp) = "%" ++ dst ++ " = " ++ ("select i1 " ++ PP.ppVal condOp ++ ", " ++ PP.ppTypedOperand ty tOp ++ ", " ++ PP.ppTypedOperand ty eOp) := by simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("select i1 " ++ PP.ppVal condOp ++ ", " ++ PP.ppTypedOperand ty tOp ++ ", " ++ PP.ppTypedOperand ty eOp).toList ++ '\n' :: rest =
        's' :: 'e' :: 'l' :: 'e' :: 'c' :: 't' :: ' ' :: 'i' :: '1' :: ' ' :: ((PP.ppVal condOp).toList ++ ',' :: ' ' :: ((PP.ppTypedOperand ty tOp).toList ++ ',' :: ' ' :: ((PP.ppTypedOperand ty eOp).toList ++ '\n' :: rest))) := by
      simp only [str_append_toList, List.append_assoc, tl_select, tl_shuf, tl_shufMid, tl_shufMid2, tl_gt, tl_insVal, tl_comma, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_select]
    rw [parseOp_raw_append (.int .i1) condOp _ hcond (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseTypedOp_append ty tOp _ ht (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseTypedOp_append ty eOp ('\n' :: rest) he hniNL hndNL]
    simp
  | call dst? retTy callee args cc retExtAttr argExtAttrs =>
    rcases hwf with ⟨hdst, hcallee, hargs, hknown⟩
    rcases hknown with ⟨hretD, hesD, hallD, hlenD⟩
    have hret : retExtAttr = none ∨ retExtAttr = some .zeroext ∨ retExtAttr = some .signext :=
      of_decide_eq_true hretD
    have hes : ∀ a ∈ argExtAttrs, a = none ∨ a = some .zeroext ∨ a = some .signext :=
      of_decide_eq_true hesD
    have hall : ¬ argExtAttrs.all (fun a => a.isNone) ∨ argExtAttrs = [] := of_decide_eq_true hallD
    have hlen : argExtAttrs = [] ∨ argExtAttrs.length = args.length := of_decide_eq_true hlenD
    let ccStr := if cc == .ccc then "" else PP.ppCC cc ++ " "
    let argStr := PP.ppCallArgs args argExtAttrs
    cases dst? with
    | none =>
      have h2 : (PP.ppInstr (.call none retTy callee args cc retExtAttr argExtAttrs)).toList ++ '\n' :: rest =
          'c' :: 'a' :: 'l' :: 'l' :: ' ' ::
            ((ccStr ++ PP.ppRetExtAttr retExtAttr ++ PP.ppType retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")").toList ++ '\n' :: rest) := by
        change ("" ++ "call " ++ ccStr ++ PP.ppRetExtAttr retExtAttr ++ PP.ppType retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")").toList ++ '\n' :: rest = _
        simp only [String.empty_append, str_append_toList, List.append_assoc, tl_call, List.cons_append, List.nil_append]
      rw [h2]
      exact parseCallRest_append none retTy callee args cc retExtAttr argExtAttrs ('\n' :: rest)
        hcallee hargs hret hes hall hlen
    | some dst =>
      have h1 : PP.ppInstr (.call (some dst) retTy callee args cc retExtAttr argExtAttrs) =
          "%" ++ dst ++ " = " ++ ("call " ++ (ccStr ++ PP.ppRetExtAttr retExtAttr ++ PP.ppType retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")")) := by
        change ("%" ++ dst ++ " = ") ++ "call " ++ ccStr ++ PP.ppRetExtAttr retExtAttr ++ PP.ppType retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")" = _
        simp only [String.append_assoc]
      rw [h1, parseInstr_dst_prefix dst _ _ (hdst dst rfl)]
      have h2 : ("call " ++ (ccStr ++ PP.ppRetExtAttr retExtAttr ++ PP.ppType retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")")).toList ++ '\n' :: rest =
          'c' :: 'a' :: 'l' :: 'l' :: ' ' ::
            ((ccStr ++ PP.ppRetExtAttr retExtAttr ++ PP.ppType retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")").toList ++ '\n' :: rest) := by
        simp only [str_append_toList, List.append_assoc, tl_alloca, tl_extVal, tl_call, List.cons_append, List.nil_append]
      rw [h2]
      exact parseCallRest_append (some dst) retTy callee args cc retExtAttr argExtAttrs ('\n' :: rest)
        hcallee hargs hret hes hall hlen
  | atomicrmw dst op ptrOp ty valOp ord align as_ =>
    rcases hwf with ⟨hdst, hptr, hval, hal⟩
    have h1 : PP.ppInstr (.atomicrmw dst op ptrOp ty valOp ord align as_) =
        "%" ++ dst ++ " = " ++ ("atomicrmw " ++ PP.ppRMW op ++ " " ++ PP.ppPtr as_ ++ " " ++ PP.ppVal ptrOp ++ ", " ++ PP.ppTypedOperand ty valOp ++ " " ++ PP.ppOrdering ord ++ PP.ppAlign align) := by
      simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("atomicrmw " ++ PP.ppRMW op ++ " " ++ PP.ppPtr as_ ++ " " ++ PP.ppVal ptrOp ++ ", " ++ PP.ppTypedOperand ty valOp ++ " " ++ PP.ppOrdering ord ++ PP.ppAlign align).toList ++ '\n' :: rest =
        'a' :: 't' :: 'o' :: 'm' :: 'i' :: 'c' :: 'r' :: 'm' :: 'w' :: ' ' :: ((PP.ppRMW op).toList ++ ' ' :: ((PP.ppPtr as_).toList ++ ' ' :: ((PP.ppVal ptrOp).toList ++ ',' :: ' ' :: ((PP.ppTypedOperand ty valOp).toList ++ ' ' :: ((PP.ppOrdering ord).toList ++ ((PP.ppAlign align).toList ++ '\n' :: rest)))))) := by
      simp only [str_append_toList, List.append_assoc, tl_load, tl_icmp, tl_fcmp, tl_atomicrmw, tl_insElem, tl_extElem, tl_sp, tl_comma, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_atomicrmw]
    rw [parseRMW_append op _]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rcases op_head_ne_a (.ptr as_) ptrOp hptr with ⟨c, cs, hca, hopc⟩
    have hpsuf : PP.ValidTypeSuffix (' ' :: ((PP.ppVal ptrOp).toList ++ ',' :: ' ' :: ((PP.ppTypedOperand ty valOp).toList ++ ' ' :: ((PP.ppOrdering ord).toList ++ ((PP.ppAlign align).toList ++ '\n' :: rest))))) := by
      rw [hopc, List.cons_append]; exact .spaceNeA c _ hca
    rw [parsePtrAddrSpace_append as_ _ hpsuf]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseOp_raw_append (.ptr as_) ptrOp _ hptr (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseTypedOp_append ty valOp _ hval (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseOrdering_append ord _]
    simp only [Bind.bind, Option.bind]
    rw [parseAlign_append align ('\n' :: rest) hal hndNL hncNL]
  | insertelement dst n et vecOp elemOp idxW idxOp =>
    rcases hwf with ⟨hdst, hvec, helem, hidx⟩
    have h1 : PP.ppInstr (.insertelement dst n et vecOp elemOp idxW idxOp) =
        "%" ++ dst ++ " = " ++ ("insertelement " ++ PP.ppTypedOperand (.vec n et) vecOp ++ ", " ++ PP.ppTypedOperand et elemOp ++ ", " ++ idxW.pp ++ " " ++ PP.ppVal idxOp) := by
      simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("insertelement " ++ PP.ppTypedOperand (.vec n et) vecOp ++ ", " ++ PP.ppTypedOperand et elemOp ++ ", " ++ idxW.pp ++ " " ++ PP.ppVal idxOp).toList ++ '\n' :: rest =
        'i' :: 'n' :: 's' :: 'e' :: 'r' :: 't' :: 'e' :: 'l' :: 'e' :: 'm' :: 'e' :: 'n' :: 't' :: ' ' :: ((PP.ppTypedOperand (.vec n et) vecOp).toList ++ ',' :: ' ' :: ((PP.ppTypedOperand et elemOp).toList ++ ',' :: ' ' :: (idxW.pp.toList ++ ' ' :: ((PP.ppVal idxOp).toList ++ '\n' :: rest)))) := by
      simp only [str_append_toList, List.append_assoc, tl_load, tl_icmp, tl_fcmp, tl_atomicrmw, tl_insElem, tl_extElem, tl_sp, tl_comma, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_insElem dst n et vecOp _ _ (parseTypedOp_append (.vec n et) vecOp _ hvec (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar]))]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseTypedOp_append et elemOp _ helem (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, beq_self_eq_true, ↓reduceIte, Parse.parseLit]
    rw [parseIntWidth_append idxW _ (fun c _ h => by injection h with hc; subst hc; decide)]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseOp_raw_append (.int idxW) idxOp ('\n' :: rest) hidx hniNL hndNL]
  | extractelement dst n et vecOp idxW idxOp =>
    rcases hwf with ⟨hdst, hvec, hidx⟩
    have h1 : PP.ppInstr (.extractelement dst n et vecOp idxW idxOp) =
        "%" ++ dst ++ " = " ++ ("extractelement " ++ PP.ppTypedOperand (.vec n et) vecOp ++ ", " ++ idxW.pp ++ " " ++ PP.ppVal idxOp) := by
      simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("extractelement " ++ PP.ppTypedOperand (.vec n et) vecOp ++ ", " ++ idxW.pp ++ " " ++ PP.ppVal idxOp).toList ++ '\n' :: rest =
        'e' :: 'x' :: 't' :: 'r' :: 'a' :: 'c' :: 't' :: 'e' :: 'l' :: 'e' :: 'm' :: 'e' :: 'n' :: 't' :: ' ' :: ((PP.ppTypedOperand (.vec n et) vecOp).toList ++ ',' :: ' ' :: (idxW.pp.toList ++ ' ' :: ((PP.ppVal idxOp).toList ++ '\n' :: rest))) := by
      simp only [str_append_toList, List.append_assoc, tl_load, tl_icmp, tl_fcmp, tl_atomicrmw, tl_insElem, tl_extElem, tl_sp, tl_comma, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_extElem dst n et vecOp _ _ (parseTypedOp_append (.vec n et) vecOp _ hvec (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar]))]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseIntWidth_append idxW _ (fun c _ h => by injection h with hc; subst hc; decide)]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseOp_raw_append (.int idxW) idxOp ('\n' :: rest) hidx hniNL hndNL]
  | shufflevector dst n m et aOp bOp mask =>
    rcases hwf with ⟨hdst, ha, hb⟩
    let maskBody := String.intercalate ", " (mask.map fun i => "i32 " ++ PP.ppInt i)
    have h1 : PP.ppInstr (.shufflevector dst n m et aOp bOp mask) =
        "%" ++ dst ++ " = " ++ ("shufflevector " ++ PP.ppTypedOperand (.vec n et) aOp ++ ", " ++ PP.ppTypedOperand (.vec m et) bOp ++ ", <" ++ PP.ppInt mask.length ++ " x i32> <" ++ maskBody ++ ">") := by
      simp only [PP.ppInstr, maskBody, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("shufflevector " ++ PP.ppTypedOperand (.vec n et) aOp ++ ", " ++ PP.ppTypedOperand (.vec m et) bOp ++ ", <" ++ PP.ppInt mask.length ++ " x i32> <" ++ maskBody ++ ">").toList ++ '\n' :: rest =
        's' :: 'h' :: 'u' :: 'f' :: 'f' :: 'l' :: 'e' :: 'v' :: 'e' :: 'c' :: 't' :: 'o' :: 'r' :: ' ' ::
          ((PP.ppTypedOperand (.vec n et) aOp).toList ++ ',' :: ' ' :: ((PP.ppTypedOperand (.vec m et) bOp).toList ++ ',' :: ' ' :: '<' :: ((PP.ppInt mask.length).toList ++ ' ' :: 'x' :: ' ' :: 'i' :: '3' :: '2' :: '>' :: ' ' :: '<' :: (maskBody.toList ++ '>' :: '\n' :: rest)))) := by
      simp only [str_append_toList, List.append_assoc, tl_select, tl_shuf, tl_shufMid, tl_shufMid2, tl_gt, tl_insVal, tl_comma, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_shuf dst n m et aOp bOp _ _ _
      (parseTypedOp_append (.vec n et) aOp _ ha (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar]))
      (parseTypedOp_append (.vec m et) bOp _ hb (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar]))]
    simp only [Bind.bind, Option.bind, beq_self_eq_true, ↓reduceIte, Parse.parseLit]
    rw [parseNat_append mask.length _ (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseMaskItems_append mask ('\n' :: rest) _ (maskItems_len_le mask ('\n' :: rest))]
    simp
  | insertvalue dst ty aggOp elemTy elemOp idxs =>
    rcases hwf with ⟨hdst, hagg, helem⟩
    have h1 : PP.ppInstr (.insertvalue dst ty aggOp elemTy elemOp idxs) =
        "%" ++ dst ++ " = " ++ ("insertvalue " ++ PP.ppTypedOperand ty aggOp ++ ", " ++ PP.ppTypedOperand elemTy elemOp ++ String.join (idxs.map fun i => ", " ++ PP.ppInt i)) := by
      simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("insertvalue " ++ PP.ppTypedOperand ty aggOp ++ ", " ++ PP.ppTypedOperand elemTy elemOp ++ String.join (idxs.map fun i => ", " ++ PP.ppInt i)).toList ++ '\n' :: rest =
        'i' :: 'n' :: 's' :: 'e' :: 'r' :: 't' :: 'v' :: 'a' :: 'l' :: 'u' :: 'e' :: ' ' ::
          ((PP.ppTypedOperand ty aggOp).toList ++ ',' :: ' ' :: ((PP.ppTypedOperand elemTy elemOp).toList ++ ((String.join (idxs.map fun i => ", " ++ PP.ppInt i)).toList ++ '\n' :: rest))) := by
      simp only [str_append_toList, List.append_assoc, tl_select, tl_shuf, tl_shufMid, tl_shufMid2, tl_gt, tl_insVal, tl_comma, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_insVal]
    rw [parseTypedOp_append ty aggOp _ hagg (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    have htail : NotIdentHead ((String.join (idxs.map fun i => ", " ++ PP.ppInt i)).toList ++ '\n' :: rest) ∧
                 NotDigitHead ((String.join (idxs.map fun i => ", " ++ PP.ppInt i)).toList ++ '\n' :: rest) := by
      cases idxs with
      | nil => exact ⟨hniNL, hndNL⟩
      | cons q qs =>
        rw [List.map_cons, String.join, List.foldl_cons, String.empty_append, str_join_append]
        simp [str_append_toList, tl_comma, NotIdentHead, NotDigitHead, isIdentChar, isDigitChar]
    rw [parseTypedOp_append elemTy elemOp _ helem htail.1 htail.2]
    simp only [Bind.bind, Option.bind]
    rw [parseNatTail_append idxs ('\n' :: rest) _ (natTail_len_le idxs ('\n' :: rest)) hncNL hndNL]
  | extractvalue dst ty aggOp idxs =>
    rcases hwf with ⟨hdst, hagg⟩
    have h1 : PP.ppInstr (.extractvalue dst ty aggOp idxs) =
        "%" ++ dst ++ " = " ++ ("extractvalue " ++ PP.ppTypedOperand ty aggOp ++ String.join (idxs.map fun i => ", " ++ PP.ppInt i)) := by
      simp only [PP.ppInstr, String.append_assoc]; rw [← @String.append_assoc " = "]; rfl
    rw [h1, parseInstr_dst_prefix dst _ _ hdst]
    have h2 : ("extractvalue " ++ PP.ppTypedOperand ty aggOp ++ String.join (idxs.map fun i => ", " ++ PP.ppInt i)).toList ++ '\n' :: rest =
        'e' :: 'x' :: 't' :: 'r' :: 'a' :: 'c' :: 't' :: 'v' :: 'a' :: 'l' :: 'u' :: 'e' :: ' ' ::
          ((PP.ppTypedOperand ty aggOp).toList ++ ((String.join (idxs.map fun i => ", " ++ PP.ppInt i)).toList ++ '\n' :: rest)) := by
      simp only [str_append_toList, List.append_assoc, tl_alloca, tl_extVal, tl_call, List.cons_append, List.nil_append]
    rw [h2]
    rw [parseDst_extVal]
    have htail : NotIdentHead ((String.join (idxs.map fun i => ", " ++ PP.ppInt i)).toList ++ '\n' :: rest) ∧
                 NotDigitHead ((String.join (idxs.map fun i => ", " ++ PP.ppInt i)).toList ++ '\n' :: rest) := by
      cases idxs with
      | nil => exact ⟨hniNL, hndNL⟩
      | cons q qs =>
        rw [List.map_cons, String.join, List.foldl_cons, String.empty_append, str_join_append]
        simp [str_append_toList, tl_comma, NotIdentHead, NotDigitHead, isIdentChar, isDigitChar]
    rw [parseTypedOp_append ty aggOp _ hagg htail.1 htail.2]
    simp only [Bind.bind, Option.bind]
    rw [parseNatTail_append idxs ('\n' :: rest) _ (natTail_len_le idxs ('\n' :: rest)) hncNL hndNL]
  | vbin dst op n w aOp bOp =>
    rcases hwf with ⟨hdst, ha, hb⟩
    cases op with
    | add =>
      exact parseInstr_vbin_append .add dst n w aOp bOp rest hdst
        (parseDst_vbin_tail .add dst ['a', 'd', 'd'] (Parse.parseBinInt (.add dst)) n w aOp bOp ('\n' :: rest) rfl
          (fun cs => parseDst_vbin_add dst cs) (parseBinInt_none_vec (.add dst) n w aOp bOp ('\n' :: rest)) ha hb hniNL hndNL)
    | sub =>
      exact parseInstr_vbin_append .sub dst n w aOp bOp rest hdst
        (parseDst_vbin_tail .sub dst ['s', 'u', 'b'] (Parse.parseBinInt (.sub dst)) n w aOp bOp ('\n' :: rest) rfl
          (fun cs => parseDst_vbin_sub dst cs) (parseBinInt_none_vec (.sub dst) n w aOp bOp ('\n' :: rest)) ha hb hniNL hndNL)
    | mul =>
      exact parseInstr_vbin_append .mul dst n w aOp bOp rest hdst
        (parseDst_vbin_tail .mul dst ['m', 'u', 'l'] (Parse.parseBinInt (.mul dst)) n w aOp bOp ('\n' :: rest) rfl
          (fun cs => parseDst_vbin_mul dst cs) (parseBinInt_none_vec (.mul dst) n w aOp bOp ('\n' :: rest)) ha hb hniNL hndNL)
    | and_ =>
      exact parseInstr_vbin_append .and_ dst n w aOp bOp rest hdst
        (parseDst_vbin_tail .and_ dst ['a', 'n', 'd'] (Parse.parsePlainBinInt (.and_ dst)) n w aOp bOp ('\n' :: rest) rfl
          (fun cs => parseDst_vbin_and dst cs) (parsePlainBinInt_none_vec (.and_ dst) n w aOp bOp ('\n' :: rest)) ha hb hniNL hndNL)
    | or_ =>
      exact parseInstr_vbin_append .or_ dst n w aOp bOp rest hdst
        (parseDst_vbin_tail .or_ dst ['o', 'r'] (Parse.parsePlainBinInt (.or_ dst)) n w aOp bOp ('\n' :: rest) rfl
          (fun cs => parseDst_vbin_or dst cs) (parsePlainBinInt_none_vec (.or_ dst) n w aOp bOp ('\n' :: rest)) ha hb hniNL hndNL)
    | xor =>
      exact parseInstr_vbin_append .xor dst n w aOp bOp rest hdst
        (parseDst_vbin_tail .xor dst ['x', 'o', 'r'] (Parse.parsePlainBinInt (.xor dst)) n w aOp bOp ('\n' :: rest) rfl
          (fun cs => parseDst_vbin_xor dst cs) (parsePlainBinInt_none_vec (.xor dst) n w aOp bOp ('\n' :: rest)) ha hb hniNL hndNL)
    | shl =>
      exact parseInstr_vbin_append .shl dst n w aOp bOp rest hdst
        (parseDst_vbin_tail .shl dst ['s', 'h', 'l'] (Parse.parseBinInt (.shl dst)) n w aOp bOp ('\n' :: rest) rfl
          (fun cs => parseDst_vbin_shl dst cs) (parseBinInt_none_vec (.shl dst) n w aOp bOp ('\n' :: rest)) ha hb hniNL hndNL)
    | lshr =>
      exact parseInstr_vbin_append .lshr dst n w aOp bOp rest hdst
        (parseDst_vbin_tail .lshr dst ['l', 's', 'h', 'r'] (Parse.parseExactBinInt (.lshr dst)) n w aOp bOp ('\n' :: rest) rfl
          (fun cs => parseDst_vbin_lshr dst cs) (parseExactBinInt_none_vec (.lshr dst) n w aOp bOp ('\n' :: rest)) ha hb hniNL hndNL)
    | ashr =>
      exact parseInstr_vbin_append .ashr dst n w aOp bOp rest hdst
        (parseDst_vbin_tail .ashr dst ['a', 's', 'h', 'r'] (Parse.parseExactBinInt (.ashr dst)) n w aOp bOp ('\n' :: rest) rfl
          (fun cs => parseDst_vbin_ashr dst cs) (parseExactBinInt_none_vec (.ashr dst) n w aOp bOp ('\n' :: rest)) ha hb hniNL hndNL)

private theorem parsePhiArmsAux_append (ty : LLVMType) (arms : List (Operand × BlockLabel))
    (rest : List Char) (fuel : Nat) (hf : arms.length ≤ fuel)
    (hne : arms ≠ []) (hwf : ∀ a ∈ arms, WellFormedOp ty a.1 ∧ ValidIdent a.2) :
    Parse.parsePhiArmsAux ty fuel
      ((String.intercalate ", " (arms.map fun (op, lbl) => "[ " ++ PP.ppBareVal ty op ++ ", %" ++ lbl ++ " ]")).toList ++ '\n' :: rest) =
      some (arms, '\n' :: rest) := by
  induction arms generalizing fuel with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases fuel with
    | zero => simp at hf
    | succ f =>
      rcases a with ⟨op, lbl⟩
      have h0 := hwf (op, lbl) (List.mem_cons_self ..)
      have hrest : ∀ x ∈ as, WellFormedOp ty x.1 ∧ ValidIdent x.2 := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
      cases as with
      | nil =>
        simp only [List.map_cons, List.map_nil, str_intercalate_cons, str_append_toList, List.append_assoc,
          tl_phiOpen, tl_phiMid, tl_phiClose, List.cons_append, List.nil_append]
        simp only [Parse.parsePhiArmsAux]
        simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
        rw [ppBareVal_eq_ppVal_of_wf ty op h0.1]
        rw [parseOp_raw_append ty op _ (wellFormedOp_toRaw ty op h0.1) (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
        simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
        rw [parseIdent_append lbl _ h0.2 (by simp [NotIdentHead, isIdentChar])]
        rfl
      | cons b bs =>
        simp only [List.map_cons]
        rw [str_intercalate_cons2]
        simp only [str_append_toList, List.append_assoc,
          tl_phiOpen, tl_phiMid, tl_phiClose, tl_comma, List.cons_append, List.nil_append]
        simp only [Parse.parsePhiArmsAux]
        simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
        rw [ppBareVal_eq_ppVal_of_wf ty op h0.1]
        rw [parseOp_raw_append ty op _ (wellFormedOp_toRaw ty op h0.1) (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
        simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
        rw [parseIdent_append lbl _ h0.2 (by simp [NotIdentHead, isIdentChar])]
        simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
        have hrec := ih f (by simp at hf; omega) (by simp) hrest
        simp only [List.map_cons] at hrec
        rw [hrec]

private theorem phiArms_len_le (ty : LLVMType) (arms : List (Operand × BlockLabel)) (rest : List Char) :
    arms.length ≤ ((String.intercalate ", " (arms.map fun (op, lbl) => "[ " ++ PP.ppBareVal ty op ++ ", %" ++ lbl ++ " ]")).toList ++ rest).length + 1 := by
  induction arms with
  | nil => simp
  | cons a as ih =>
    rcases a with ⟨op, lbl⟩
    cases as with
    | nil =>
      simp only [List.map_cons, List.map_nil, str_intercalate_cons, str_append_toList, tl_phiOpen,
        List.length_append, List.length_cons, List.length_nil]
      omega
    | cons b bs =>
      simp only [List.map_cons, str_intercalate_cons, str_append_toList, tl_comma, List.length_append, List.length_cons] at ih ⊢
      omega

private theorem parsePhi_append (p : PhiNode) (rest : List Char) (hwf : WellFormedPhi p) :
    Parse.parsePhi ((PP.ppPhi p).toList ++ '\n' :: rest) = some (p, '\n' :: rest) := by
  rcases hwf with ⟨hdst, hne, harms⟩
  have h1 : (PP.ppPhi p).toList ++ '\n' :: rest =
      '%' :: (p.dst.toList ++ ' ' :: '=' :: ' ' :: 'p' :: 'h' :: 'i' :: ' ' ::
        ((PP.ppType p.ty).toList ++ ' ' :: ((String.intercalate ", " (p.incomings.map fun x => "[ " ++ PP.ppBareVal p.ty x.1 ++ ", %" ++ x.2 ++ " ]")).toList ++ '\n' :: rest))) := by
    simp only [PP.ppPhi, str_append_toList, List.append_assoc, tl_pct, tl_eqPhi, tl_sp, List.cons_append, List.nil_append]
  rw [h1]
  simp only [Parse.parsePhi]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseIdent_append p.dst _ hdst (by simp [NotIdentHead, isIdentChar])]
  simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
  have hsuf : PP.ValidTypeSuffix (' ' :: ((String.intercalate ", " (p.incomings.map fun x => "[ " ++ PP.ppBareVal p.ty x.1 ++ ", %" ++ x.2 ++ " ]")).toList ++ '\n' :: rest)) := by
    cases hinc : p.incomings with
    | nil => exact absurd hinc hne
    | cons a as =>
      rw [List.map_cons]
      cases as with
      | nil => simp [str_intercalate_cons, str_append_toList, tl_phiOpen]; exact .spaceNeA '[' _ (by decide)
      | cons b bs => simp [str_intercalate_cons2, str_append_toList, tl_phiOpen]; exact .spaceNeA '[' _ (by decide)
  rw [parseTypeFull_append p.ty _ hsuf]
  simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
  rw [parsePhiArmsAux_append p.ty p.incomings rest _ (phiArms_len_le p.ty p.incomings ('\n' :: rest)) hne harms]

private theorem parseSwitchCasesAux_append (w : IntWidth) (cases_ : List (BitVec w.bits × BlockLabel))
    (rest : List Char) (fuel : Nat) (hf : cases_.length < fuel)
    (hwf : ∀ c ∈ cases_, ValidIdent c.2) :
    Parse.parseSwitchCasesAux w fuel
      ((String.intercalate "\n" (cases_.map fun (k, lbl) => "    " ++ w.pp ++ " " ++ PP.ppInt k.toNat ++ ", label %" ++ lbl)).toList ++ '\n' :: ' ' :: ' ' :: ']' :: rest) =
      some (cases_, rest) := by
  induction cases_ generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f => rfl
  | cons c cs ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rcases c with ⟨k, lbl⟩
      have h0 := hwf (k, lbl) (List.mem_cons_self ..)
      have hrest : ∀ x ∈ cs, ValidIdent x.2 := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
      cases cs with
      | nil =>
        simp only [List.map_cons, List.map_nil, str_intercalate_cons, str_append_toList, List.append_assoc,
          tl_sp4, tl_sp, tl_lblPct, List.cons_append, List.nil_append]
        have hstep : ∀ xs, Parse.parseSwitchCasesAux w (f + 1) (' ' :: ' ' :: ' ' :: ' ' :: xs) =
            (do let (w', r2) ← Parse.parseIntWidth xs
                if w' == w then
                  let r3 ← Parse.parseLit [' '] r2
                  let (k, r4) ← Parse.parseNat r3
                  let r5 ← Parse.parseLit [',', ' ', 'l', 'a', 'b', 'e', 'l', ' ', '%'] r4
                  let (lbl, r6) ← Parse.parseIdent r5
                  match r6 with
                  | '\n' :: ' ' :: ' ' :: ']' :: r7 => some ([(BitVec.ofNat w.bits k, lbl)], r7)
                  | '\n' :: r7 =>
                    let (more, r8) ← Parse.parseSwitchCasesAux w f r7
                    some ((BitVec.ofNat w.bits k, lbl) :: more, r8)
                  | _ => none
                else none) := fun _ => rfl
        rw [hstep, parseIntWidth_append w _ (fun c _ h => by injection h with hc; subst hc; decide)]
        simp only [beq_self_eq_true, ↓reduceIte, Parse.parseLit, Bind.bind, Option.bind]
        rw [parseNat_append k.toNat _ (by simp [NotDigitHead, isDigitChar])]
        simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
        rw [parseIdent_append lbl _ h0 (by simp [NotIdentHead, isIdentChar])]
        simp [BitVec.ofNat_toNat]
      | cons c2 cs2 =>
        simp only [List.map_cons]
        rw [str_intercalate_cons2]
        simp only [str_append_toList, List.append_assoc,
          tl_sp4, tl_sp, tl_lblPct, tl_nl, List.cons_append, List.nil_append]
        have hstep : ∀ xs, Parse.parseSwitchCasesAux w (f + 1) (' ' :: ' ' :: ' ' :: ' ' :: xs) =
            (do let (w', r2) ← Parse.parseIntWidth xs
                if w' == w then
                  let r3 ← Parse.parseLit [' '] r2
                  let (k, r4) ← Parse.parseNat r3
                  let r5 ← Parse.parseLit [',', ' ', 'l', 'a', 'b', 'e', 'l', ' ', '%'] r4
                  let (lbl, r6) ← Parse.parseIdent r5
                  match r6 with
                  | '\n' :: ' ' :: ' ' :: ']' :: r7 => some ([(BitVec.ofNat w.bits k, lbl)], r7)
                  | '\n' :: r7 =>
                    let (more, r8) ← Parse.parseSwitchCasesAux w f r7
                    some ((BitVec.ofNat w.bits k, lbl) :: more, r8)
                  | _ => none
                else none) := fun _ => rfl
        rw [hstep, parseIntWidth_append w _ (fun c _ h => by injection h with hc; subst hc; decide)]
        simp only [beq_self_eq_true, ↓reduceIte, Parse.parseLit, Bind.bind, Option.bind]
        rw [parseNat_append k.toNat _ (by simp [NotDigitHead, isDigitChar])]
        simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
        rw [parseIdent_append lbl _ h0 (by simp [NotIdentHead, isIdentChar])]
        simp only [Bind.bind, Option.bind]
        have htail4 : ∃ xs, (String.intercalate "\n" (("    " ++ w.pp ++ " " ++ PP.ppInt c2.1.toNat ++ ", label %" ++ c2.2) :: List.map (fun x => "    " ++ w.pp ++ " " ++ PP.ppInt x.1.toNat ++ ", label %" ++ x.2) cs2)).toList ++ '\n' :: ' ' :: ' ' :: ']' :: rest =
            ' ' :: ' ' :: ' ' :: ' ' :: xs := by
          cases cs2 with
          | nil =>
            simp only [List.map_nil, str_intercalate_cons, str_append_toList, List.append_assoc, tl_sp4, List.cons_append, List.nil_append]
            exact ⟨_, rfl⟩
          | cons c3 cs3 =>
            simp only [List.map_cons]
            rw [str_intercalate_cons2]
            simp only [str_append_toList, List.append_assoc, tl_sp4, List.cons_append, List.nil_append]
            exact ⟨_, rfl⟩
        rcases htail4 with ⟨xs4, hxs4⟩
        have hrec := ih f (by simp at hf; omega) hrest
        simp only [List.map_cons] at hrec
        rw [hxs4] at hrec ⊢
        change Option.bind (Parse.parseSwitchCasesAux w f (' ' :: ' ' :: ' ' :: ' ' :: xs4)) (fun q => some ((BitVec.ofNat w.bits k.toNat, lbl) :: q.1, q.2)) = _
        rw [hrec]
        simp [BitVec.ofNat_toNat]

private theorem switchCases_len_le (w : IntWidth) (cases_ : List (BitVec w.bits × BlockLabel)) (rest : List Char) :
    cases_.length < ((String.intercalate "\n" (cases_.map fun (k, lbl) => "    " ++ w.pp ++ " " ++ PP.ppInt k.toNat ++ ", label %" ++ lbl)).toList ++ '\n' :: ' ' :: ' ' :: ']' :: rest).length + 1 := by
  induction cases_ with
  | nil => simp
  | cons c cs ih =>
    rcases c with ⟨k, lbl⟩
    cases cs with
    | nil =>
      simp only [List.map_cons, List.map_nil, str_intercalate_cons, str_append_toList, tl_sp4,
        List.length_append, List.length_cons, List.length_nil]
      omega
    | cons c2 cs2 =>
      simp only [List.map_cons, str_intercalate_cons, str_append_toList, tl_nl, List.length_append, List.length_cons] at ih ⊢
      omega

private theorem parseTerm_append (t : Terminator) (rest : List Char) (hwf : WellFormedTerm t) :
    Parse.parseTerm ((PP.ppTerm t).toList ++ '\n' :: rest) = some (t, '\n' :: rest) := by
  have hniNL : NotIdentHead ('\n' :: rest) := by simp [NotIdentHead, isIdentChar]
  have hndNL : NotDigitHead ('\n' :: rest) := by simp [NotDigitHead, isDigitChar]
  cases t with
  | br lbl =>
    have h1 : (PP.ppTerm (.br lbl)).toList ++ '\n' :: rest =
        'b' :: 'r' :: ' ' :: 'l' :: 'a' :: 'b' :: 'e' :: 'l' :: ' ' :: '%' :: (lbl.toList ++ '\n' :: rest) := by
      simp only [PP.ppTerm, str_append_toList, tl_brLbl, tl_retSp, List.cons_append, List.nil_append]
    rw [h1]
    simp only [Parse.parseTerm]
    rw [parseIdent_append lbl ('\n' :: rest) hwf hniNL]
    rfl
  | condBr cOp tLbl eLbl =>
    rcases hwf with ⟨hc, ht, he⟩
    have h1 : (PP.ppTerm (.condBr cOp tLbl eLbl)).toList ++ '\n' :: rest =
        'b' :: 'r' :: ' ' :: 'i' :: '1' :: ' ' :: ((PP.ppVal cOp).toList ++ ',' :: ' ' :: 'l' :: 'a' :: 'b' :: 'e' :: 'l' :: ' ' :: '%' :: (tLbl.toList ++ ',' :: ' ' :: 'l' :: 'a' :: 'b' :: 'e' :: 'l' :: ' ' :: '%' :: (eLbl.toList ++ '\n' :: rest))) := by
      simp only [PP.ppTerm, str_append_toList, List.append_assoc, tl_brI1, tl_lblPct, List.cons_append, List.nil_append]
    rw [h1]
    simp only [Parse.parseTerm]
    rw [parseOp_raw_append (.int .i1) cOp _ hc (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseIdent_append tLbl _ ht (by simp [NotIdentHead, isIdentChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseIdent_append eLbl ('\n' :: rest) he hniNL]
  | switch w scrut defLbl cases_ =>
    rcases hwf with ⟨hs, hd, hc⟩
    have h1 : (PP.ppTerm (.switch w scrut defLbl cases_)).toList ++ '\n' :: rest =
        's' :: 'w' :: 'i' :: 't' :: 'c' :: 'h' :: ' ' :: (w.pp.toList ++ ' ' :: ((PP.ppVal scrut).toList ++ ',' :: ' ' :: 'l' :: 'a' :: 'b' :: 'e' :: 'l' :: ' ' :: '%' :: (defLbl.toList ++ ' ' :: '[' :: '\n' :: ((String.intercalate "\n" (cases_.map fun (k, lbl) => "    " ++ w.pp ++ " " ++ PP.ppInt k.toNat ++ ", label %" ++ lbl)).toList ++ '\n' :: ' ' :: ' ' :: ']' :: '\n' :: rest)))) := by
      simp only [PP.ppTerm, str_append_toList, List.append_assoc, tl_switch, tl_sp, tl_lblPct, tl_swOpen, tl_swClose, List.cons_append, List.nil_append]
    rw [h1]
    simp only [Parse.parseTerm]
    rw [parseIntWidth_append w _ (fun c _ h => by injection h with hc; subst hc; decide)]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseOp_raw_append (.int w) scrut _ hs (by simp [NotIdentHead, isIdentChar]) (by simp [NotDigitHead, isDigitChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseIdent_append defLbl _ hd (by simp [NotIdentHead, isIdentChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [parseSwitchCasesAux_append w cases_ ('\n' :: rest) _ (switchCases_len_le w cases_ ('\n' :: rest)) hc]
  | ret rv =>
    cases rv with
    | none => rfl
    | some p =>
      rcases p with ⟨ty, op⟩
      rcases hwf with ⟨hne, hop⟩
      rcases typeChars_head_ne_v ty hne with ⟨c, cs, hcv, hty⟩
      have h1 : (PP.ppTerm (.ret (some (ty, op)))).toList ++ '\n' :: rest =
          'r' :: 'e' :: 't' :: ' ' :: ((PP.ppTypedOperand ty op).toList ++ '\n' :: rest) := by
        simp only [PP.ppTerm, str_append_toList, tl_brLbl, tl_retSp, List.cons_append, List.nil_append]
      rw [h1]
      have hneVoid : ∀ r, (PP.ppTypedOperand ty op).toList ++ '\n' :: rest ≠ 'v' :: 'o' :: 'i' :: 'd' :: r := by
        intro r heq
        simp only [PP.ppTypedOperand, str_append_toList, List.append_assoc, hty, List.cons_append] at heq
        injection heq with hc'
        exact absurd hc' hcv
      have htermStep : Parse.parseTerm ('r' :: 'e' :: 't' :: ' ' :: ((PP.ppTypedOperand ty op).toList ++ '\n' :: rest)) =
          (do let (tv, r1) ← Parse.parseTypedOp ((PP.ppTypedOperand ty op).toList ++ '\n' :: rest); some (.ret (some tv), r1)) := by
        unfold Parse.parseTerm
        split <;> simp_all
      rw [htermStep, parseTypedOp_append ty op ('\n' :: rest) hop hniNL hndNL]
      rfl
  | unreachable => rfl

private theorem parsePhi_on_instr_none (ins : LLVMInstr) (rest : List Char)
    (hwf : WellFormedInstr ins) :
    Parse.parsePhi ((PP.ppInstr ins).toList ++ rest) = none := by
  have hdst_ne_phi : ∀ (dst : String) (s : String) (c : Char) (cs : List Char),
      ValidIdent dst → s.toList = c :: cs → c ≠ 'p' →
      Parse.parsePhi (("%" ++ dst ++ " = " ++ s).toList ++ rest) = none := by
    intro dst s c cs hdst hs hcp
    simp only [str_append_toList, List.append_assoc, tl_pct, tl_eq, List.cons_append, List.nil_append]
    simp only [Parse.parsePhi]
    simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    rw [parseIdent_append dst _ hdst (by simp [NotIdentHead, isIdentChar])]
    simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
    rw [hs, List.cons_append]
    have hne : ('p' == c) = false := by simp [hcp.symm]
    simp [Parse.parseLit, hne]
  have hdst_ne_phi_r : ∀ (dst pfx rhs : String) (c : Char) (cs : List Char),
      ValidIdent dst → pfx.toList = c :: cs → c ≠ 'p' →
      Parse.parsePhi (("%" ++ (dst ++ ((" = " ++ pfx) ++ rhs))).toList ++ rest) = none := by
    intro dst pfx rhs c cs hdst hpfx hcp
    have heq : "%" ++ (dst ++ ((" = " ++ pfx) ++ rhs)) = "%" ++ dst ++ " = " ++ (pfx ++ rhs) := by
      simp only [String.append_assoc]
    rw [heq]
    exact hdst_ne_phi dst (pfx ++ rhs) c (cs ++ rhs.toList) hdst (by rw [str_append_toList, hpfx, List.cons_append]) hcp
  cases ins with
  | store _ _ _ _ _ _ =>
    simp [PP.ppInstr, str_append_toList, tl_store, Parse.parsePhi, Parse.parseLit]
  | call dst? retTy callee args cc retExtAttr argExtAttrs =>
    let ccStr := if cc == .ccc then "" else PP.ppCC cc ++ " "
    let argStr := PP.ppCallArgs args argExtAttrs
    cases dst? with
    | none =>
      change Parse.parsePhi (("" ++ "call " ++ ccStr ++ PP.ppRetExtAttr retExtAttr ++ PP.ppType retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")").toList ++ rest) = none
      simp only [String.empty_append, str_append_toList, List.append_assoc, tl_call, List.cons_append, List.nil_append]
      rfl
    | some dst =>
      have h1 : PP.ppInstr (.call (some dst) retTy callee args cc retExtAttr argExtAttrs) =
          "%" ++ dst ++ " = " ++ ("call " ++ (ccStr ++ PP.ppRetExtAttr retExtAttr ++ PP.ppType retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")")) := by
        change ("%" ++ dst ++ " = ") ++ "call " ++ ccStr ++ PP.ppRetExtAttr retExtAttr ++ PP.ppType retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")" = _
        simp only [String.append_assoc]
      rw [h1]
      exact hdst_ne_phi dst _ 'c' _ (hwf.1 dst rfl) (by simp only [str_append_toList, tl_call, List.cons_append]; rfl) (by decide)
  | ptrtoint dst as_ op dw =>
    rcases hwf with ⟨hdst, _⟩
    have h1 : (PP.ppInstr (.ptrtoint dst as_ op dw)).toList ++ rest =
        '%' :: (dst.toList ++ ' ' :: '=' :: ' ' :: 'p' :: 't' :: 'r' :: 't' :: 'o' :: 'i' :: 'n' :: 't' :: ' ' ::
          ((PP.ppPtr as_ ++ " " ++ PP.ppVal op ++ " to " ++ dw.pp).toList ++ rest)) := by
      simp only [PP.ppInstr, PP.ppPtr, str_append_toList, List.append_assoc, tl_pct, tl_ptrtointSp, List.cons_append, List.nil_append]
    rw [h1]
    simp only [Parse.parsePhi]
    simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    rw [parseIdent_append dst _ hdst (by simp [NotIdentHead, isIdentChar])]
    rfl
  | getelementptr dst inb ty baseOp idxs as_ =>
    have h1 : PP.ppInstr (.getelementptr dst inb ty baseOp idxs as_) = "%" ++ dst ++ " = " ++ PP.ppGEP inb ty baseOp idxs as_ := by
      simp [PP.ppInstr, String.append_assoc]
    rw [h1]
    exact hdst_ne_phi dst _ 'g' _ hwf.1 (by simp only [PP.ppGEP, str_append_toList, List.append_assoc, tl_gep, List.cons_append]; rfl) (by decide)
  | alloca dst _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "alloca " _ 'a' _ hwf.1 rfl (by decide)
  | load dst _ _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "load" _ 'l' _ hwf.1 rfl (by decide)
  | add dst _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "add" _ 'a' _ hwf.1 rfl (by decide)
  | sub dst _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "sub" _ 's' _ hwf.1 rfl (by decide)
  | mul dst _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "mul" _ 'm' _ hwf.1 rfl (by decide)
  | udiv dst _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "udiv" _ 'u' _ hwf.1 rfl (by decide)
  | sdiv dst _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "sdiv" _ 's' _ hwf.1 rfl (by decide)
  | urem dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "urem " _ 'u' _ hwf.1 rfl (by decide)
  | srem dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "srem " _ 's' _ hwf.1 rfl (by decide)
  | and_ dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "and " _ 'a' _ hwf.1 rfl (by decide)
  | or_ dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "or " _ 'o' _ hwf.1 rfl (by decide)
  | xor dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "xor " _ 'x' _ hwf.1 rfl (by decide)
  | shl dst _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "shl" _ 's' _ hwf.1 rfl (by decide)
  | lshr dst _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "lshr" _ 'l' _ hwf.1 rfl (by decide)
  | ashr dst _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "ashr" _ 'a' _ hwf.1 rfl (by decide)
  | icmp dst _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "icmp " _ 'i' _ hwf.1 rfl (by decide)
  | fadd dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "fadd " _ 'f' _ hwf.1 rfl (by decide)
  | fsub dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "fsub " _ 'f' _ hwf.1 rfl (by decide)
  | fmul dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "fmul " _ 'f' _ hwf.1 rfl (by decide)
  | fdiv dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "fdiv " _ 'f' _ hwf.1 rfl (by decide)
  | fcmp dst _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "fcmp " _ 'f' _ hwf.1 rfl (by decide)
  | zext dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "zext " _ 'z' _ hwf.1 rfl (by decide)
  | sext dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "sext " _ 's' _ hwf.1 rfl (by decide)
  | trunc dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "trunc " _ 't' _ hwf.1 rfl (by decide)
  | bitcast dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "bitcast " _ 'b' _ hwf.1 rfl (by decide)
  | inttoptr dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "inttoptr " _ 'i' _ hwf.1 rfl (by decide)
  | select dst _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "select i1 " _ 's' _ hwf.1 rfl (by decide)
  | atomicrmw dst _ _ _ _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "atomicrmw " _ 'a' _ hwf.1 rfl (by decide)
  | insertelement dst _ _ _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "insertelement " _ 'i' _ hwf.1 rfl (by decide)
  | extractelement dst _ _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "extractelement " _ 'e' _ hwf.1 rfl (by decide)
  | shufflevector dst _ _ _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "shufflevector " _ 's' _ hwf.1 rfl (by decide)
  | insertvalue dst _ _ _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "insertvalue " _ 'i' _ hwf.1 rfl (by decide)
  | extractvalue dst _ _ _ =>
    simp only [PP.ppInstr, String.append_assoc]
    exact hdst_ne_phi_r dst "extractvalue " _ 'e' _ hwf.1 rfl (by decide)
  | vbin dst op _ _ _ _ =>
    cases op with
    | add =>
      simp only [PP.ppInstr, PP.ppVBinOp, String.append_assoc]
      exact hdst_ne_phi_r dst "add " _ 'a' _ hwf.1 rfl (by decide)
    | sub =>
      simp only [PP.ppInstr, PP.ppVBinOp, String.append_assoc]
      exact hdst_ne_phi_r dst "sub " _ 's' _ hwf.1 rfl (by decide)
    | mul =>
      simp only [PP.ppInstr, PP.ppVBinOp, String.append_assoc]
      exact hdst_ne_phi_r dst "mul " _ 'm' _ hwf.1 rfl (by decide)
    | and_ =>
      simp only [PP.ppInstr, PP.ppVBinOp, String.append_assoc]
      exact hdst_ne_phi_r dst "and " _ 'a' _ hwf.1 rfl (by decide)
    | or_ =>
      simp only [PP.ppInstr, PP.ppVBinOp, String.append_assoc]
      exact hdst_ne_phi_r dst "or " _ 'o' _ hwf.1 rfl (by decide)
    | xor =>
      simp only [PP.ppInstr, PP.ppVBinOp, String.append_assoc]
      exact hdst_ne_phi_r dst "xor " _ 'x' _ hwf.1 rfl (by decide)
    | shl =>
      simp only [PP.ppInstr, PP.ppVBinOp, String.append_assoc]
      exact hdst_ne_phi_r dst "shl " _ 's' _ hwf.1 rfl (by decide)
    | lshr =>
      simp only [PP.ppInstr, PP.ppVBinOp, String.append_assoc]
      exact hdst_ne_phi_r dst "lshr " _ 'l' _ hwf.1 rfl (by decide)
    | ashr =>
      simp only [PP.ppInstr, PP.ppVBinOp, String.append_assoc]
      exact hdst_ne_phi_r dst "ashr " _ 'a' _ hwf.1 rfl (by decide)

private theorem parsePhi_on_term_none (t : Terminator) (rest : List Char) :
    Parse.parsePhi ((PP.ppTerm t).toList ++ rest) = none := by
  cases t with
  | br _ => simp [PP.ppTerm, str_append_toList, tl_brLbl, Parse.parsePhi, Parse.parseLit]
  | condBr _ _ _ => simp [PP.ppTerm, str_append_toList, tl_brI1, Parse.parsePhi, Parse.parseLit]
  | switch _ _ _ _ => simp [PP.ppTerm, str_append_toList, tl_switch, Parse.parsePhi, Parse.parseLit]
  | ret rv => cases rv <;> simp [PP.ppTerm, str_append_toList, tl_retSp, Parse.parsePhi, Parse.parseLit]
  | unreachable => rfl

private theorem parseInstr_on_term_none (t : Terminator) (rest : List Char) :
    Parse.parseInstr ((PP.ppTerm t).toList ++ rest) = none := by
  cases t with
  | br _ => simp [PP.ppTerm, str_append_toList, tl_brLbl, Parse.parseInstr]
  | condBr _ _ _ => simp [PP.ppTerm, str_append_toList, tl_brI1, Parse.parseInstr]
  | switch _ _ _ _ => simp [PP.ppTerm, str_append_toList, tl_switch, Parse.parseInstr]
  | ret rv => cases rv <;> simp [PP.ppTerm, str_append_toList, tl_retSp, Parse.parseInstr]
  | unreachable => rfl

private theorem parseBlockPhis_nil_stop (f : Nat) (tail : List Char)
    (hstop : ∀ r, tail = ' ' :: ' ' :: r → Parse.parsePhi r = none) :
    Parse.parseBlockPhis (f + 1) tail = ([], tail) := by
  cases tail with
  | nil => rfl
  | cons c1 cs1 =>
    cases cs1 with
    | nil => unfold Parse.parseBlockPhis; split <;> simp_all
    | cons c2 cs2 =>
      by_cases h1 : c1 = ' '
      · by_cases h2 : c2 = ' '
        · subst h1; subst h2
          simp only [Parse.parseBlockPhis, hstop cs2 rfl]
        · unfold Parse.parseBlockPhis; split <;> simp_all
      · unfold Parse.parseBlockPhis; split <;> simp_all

private theorem parseBlockPhis_append (phis : List PhiNode) (tail : List Char)
    (fuel : Nat) (hf : phis.length < fuel)
    (hwf : ∀ p ∈ phis, WellFormedPhi p)
    (hstop : ∀ r, tail = ' ' :: ' ' :: r → Parse.parsePhi r = none) :
    Parse.parseBlockPhis fuel
      ((String.join (phis.map fun p => "  " ++ PP.ppPhi p ++ "\n")).toList ++ tail) =
      (phis, tail) := by
  induction phis generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.map_nil, String.join, tl_empty, List.nil_append]
      exact parseBlockPhis_nil_stop f tail hstop
  | cons p ps ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hp0 := hwf p (List.mem_cons_self ..)
      have hps : ∀ q ∈ ps, WellFormedPhi q := fun q hq => hwf q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, str_join_cons, str_append_toList, List.append_assoc, tl_sp2, tl_nl,
        List.cons_append, List.nil_append]
      simp only [Parse.parseBlockPhis]
      rw [parsePhi_append p _ hp0]
      simp only [ih f (by simp at hf; omega) hps]

private theorem parseBlockBody_nil_stop (f : Nat) (tail : List Char)
    (hstop : ∀ r, tail = ' ' :: ' ' :: r → Parse.parseInstr r = none) :
    Parse.parseBlockBody (f + 1) tail = ([], tail) := by
  cases tail with
  | nil => rfl
  | cons c1 cs1 =>
    cases cs1 with
    | nil => unfold Parse.parseBlockBody; split <;> simp_all
    | cons c2 cs2 =>
      by_cases h1 : c1 = ' '
      · by_cases h2 : c2 = ' '
        · subst h1; subst h2
          simp only [Parse.parseBlockBody, hstop cs2 rfl]
        · unfold Parse.parseBlockBody; split <;> simp_all
      · unfold Parse.parseBlockBody; split <;> simp_all

private theorem parseBlockBody_append (body : List LLVMInstr) (tail : List Char)
    (fuel : Nat) (hf : body.length < fuel)
    (hwf : ∀ i ∈ body, WellFormedInstr i)
    (hstop : ∀ r, tail = ' ' :: ' ' :: r → Parse.parseInstr r = none) :
    Parse.parseBlockBody fuel
      ((String.join (body.map fun i => "  " ++ PP.ppInstr i ++ "\n")).toList ++ tail) =
      (body, tail) := by
  induction body generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.map_nil, String.join, tl_empty, List.nil_append]
      exact parseBlockBody_nil_stop f tail hstop
  | cons ins restI ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hi0 := hwf ins (List.mem_cons_self ..)
      have hrest : ∀ i ∈ restI, WellFormedInstr i := fun i hi => hwf i (List.mem_cons_of_mem _ hi)
      simp only [List.map_cons, str_join_cons, str_append_toList, List.append_assoc, tl_sp2, tl_nl,
        List.cons_append, List.nil_append]
      simp only [Parse.parseBlockBody]
      rw [parseInstr_append ins _ hi0]
      simp only [ih f (by simp at hf; omega) hrest]

private theorem join_lines_len_le {α : Type} (xs : List α) (f : α → String) (tail : List Char) :
    xs.length < ((String.join (xs.map fun x => "  " ++ f x ++ "\n")).toList ++ tail).length + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, String.join, List.foldl_cons, String.empty_append]
    rw [str_join_append]
    simp only [str_append_toList, tl_sp2, tl_nl, List.length_append, List.length_cons] at ih ⊢
    omega

private theorem parseBlock_append (b : LLVMBlock) (rest : List Char) (hwf : WellFormedBlock b) :
    Parse.parseBlock ((PP.ppBlock b).toList ++ '\n' :: rest) = some (b, '\n' :: rest) := by
  rcases hwf with ⟨hlbl, hphis, hbody, hterm⟩
  have hblkStr : PP.ppBlock b =
      b.label ++ ":\n" ++
        String.join (b.phis.map fun p => "  " ++ PP.ppPhi p ++ "\n") ++
        String.join (b.body.map fun i => "  " ++ PP.ppInstr i ++ "\n") ++
        "  " ++ PP.ppTerm b.term := by
    unfold PP.ppBlock
    rw [intercalate_nl_lines]
    simp only [List.map_append, List.map_map, Function.comp_def]
    have hjoinApp : ∀ (l1 l2 : List String), String.join (l1 ++ l2) = String.join l1 ++ String.join l2 := by
      intro l1 l2
      induction l1 with
      | nil => simp [String.join]
      | cons a as ih =>
        simp only [List.cons_append, String.join, List.foldl_cons, String.empty_append]
        rw [str_join_append, str_join_append, ih]; simp only [String.append_assoc]; rfl
    rw [hjoinApp]
    simp [String.append_assoc]
  rw [hblkStr]
  simp only [str_append_toList, List.append_assoc, tl_colonNl, tl_sp2, List.cons_append, List.nil_append]
  simp only [Parse.parseBlock]
  rw [parseIdent_append b.label _ hlbl (by simp [NotIdentHead, isIdentChar])]
  simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
  let afterPhis : List Char :=
    (String.join (b.body.map fun i => "  " ++ PP.ppInstr i ++ "\n")).toList ++
      ' ' :: ' ' :: ((PP.ppTerm b.term).toList ++ '\n' :: rest)
  have hstopPhi : ∀ r, afterPhis = ' ' :: ' ' :: r → Parse.parsePhi r = none := by
    intro r hr
    cases hb : b.body with
    | nil =>
      simp only [afterPhis, hb, List.map_nil, String.join, tl_empty, List.nil_append] at hr
      injection hr with _ h1; injection h1 with _ hr'
      rw [← hr']
      exact parsePhi_on_term_none b.term ('\n' :: rest)
    | cons ins restI =>
      have hi0 := hbody ins (hb ▸ List.mem_cons_self ..)
      simp only [afterPhis, hb, List.map_cons, String.join, List.foldl_cons, String.empty_append] at hr
      rw [str_join_append] at hr
      simp only [str_append_toList, List.append_assoc, tl_sp2, List.cons_append, List.nil_append] at hr
      injection hr with _ h1; injection h1 with _ hr'
      rw [← hr']
      exact parsePhi_on_instr_none ins _ hi0
  have hphiLen := join_lines_len_le b.phis PP.ppPhi afterPhis
  rw [show (String.join (List.map (fun p => "  " ++ PP.ppPhi p ++ "\n") b.phis)).toList ++
      ((String.join (List.map (fun i => "  " ++ PP.ppInstr i ++ "\n") b.body)).toList ++
        ' ' :: ' ' :: ((PP.ppTerm b.term).toList ++ '\n' :: rest)) =
      (String.join (b.phis.map fun p => "  " ++ PP.ppPhi p ++ "\n")).toList ++ afterPhis from rfl]
  rw [parseBlockPhis_append b.phis afterPhis _ hphiLen hphis hstopPhi]
  simp only
  have hstopBody : ∀ r, (' ' :: ' ' :: ((PP.ppTerm b.term).toList ++ '\n' :: rest)) = ' ' :: ' ' :: r → Parse.parseInstr r = none := by
    intro r hr
    injection hr with _ h1; injection h1 with _ hr'
    rw [← hr']
    exact parseInstr_on_term_none b.term ('\n' :: rest)
  have hbodyLen := join_lines_len_le b.body PP.ppInstr (' ' :: ' ' :: ((PP.ppTerm b.term).toList ++ '\n' :: rest))
  rw [parseBlockBody_append b.body (' ' :: ' ' :: ((PP.ppTerm b.term).toList ++ '\n' :: rest)) _ hbodyLen hbody hstopBody]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseTerm_append b.term rest hterm]

private theorem parseParamAttrs_step (f : Nat) (cs r1 : List Char) (a : ParamAttr)
    (hne : ∀ r, cs ≠ '%' :: r) (h : Parse.parseAttr cs = some (a, r1)) :
    Parse.parseParamAttrs (f + 1) (' ' :: cs) =
      Option.bind (Parse.parseParamAttrs f r1) (fun p => some (a :: p.1, p.2)) := by
  cases cs with
  | nil => simp [Parse.parseAttr] at h
  | cons c cs =>
    by_cases hc : c = '%'
    · subst hc; exact absurd rfl (hne cs)
    · conv => lhs; unfold Parse.parseParamAttrs
      split
      · omega
      · rename_i r heq; injection heq with _ h2; injection h2 with h1; exact absurd h1 hc
      · rename_i fuel' r h1 h2; injection h1 with hf; subst hf; injection h2 with _ hr; subst hr; simp [h]
      · simp_all

private theorem parseParamAttrs_append (attrs : List ParamAttr) (rest : List Char)
    (fuel : Nat) (hf : attrs.length < fuel) :
    let attrStr := if attrs.isEmpty then "" else " " ++ String.intercalate " " (attrs.map PP.ppAttr)
    Parse.parseParamAttrs fuel (attrStr.toList ++ ' ' :: '%' :: rest) = some (attrs, '%' :: rest) := by
  induction attrs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f => rfl
  | cons a as ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      cases as with
      | nil =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          str_intercalate_cons, str_append_toList, List.append_assoc, tl_sp, List.cons_append, List.nil_append]
        have hne : ∀ r, (PP.ppAttr a).toList ++ (' ' :: '%' :: rest) ≠ '%' :: r := by
          cases a <;> intro r h <;> cases h
        rw [parseParamAttrs_step f _ _ a hne (parseAttr_append a (' ' :: '%' :: rest))]
        cases f with
        | zero => simp at hf
        | succ f' => rfl
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        rw [str_intercalate_cons2]
        simp only [str_append_toList, List.append_assoc, tl_sp, List.cons_append, List.nil_append]
        have hne : ∀ r, (PP.ppAttr a).toList ++ ' ' :: ((String.intercalate " " (PP.ppAttr b :: List.map PP.ppAttr bs)).toList ++ ' ' :: '%' :: rest) ≠ '%' :: r := by
          cases a <;> intro r h <;> cases h
        rw [parseParamAttrs_step f _ _ a hne (parseAttr_append a _)]
        have hrec := ih f (by simp at hf; omega)
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          str_append_toList, List.append_assoc, tl_sp, List.cons_append, List.nil_append] at hrec
        rw [hrec]; rfl

private theorem paramAttrs_len_le (attrs : List ParamAttr) (rest : List Char) :
    let attrStr := if attrs.isEmpty then "" else " " ++ String.intercalate " " (attrs.map PP.ppAttr)
    attrs.length < (attrStr.toList ++ ' ' :: '%' :: rest).length + 1 := by
  induction attrs with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        str_intercalate_cons, str_append_toList, tl_sp, List.length_append, List.length_cons, List.length_nil]
      omega
    | cons b bs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        str_intercalate_cons, str_append_toList, tl_sp, List.length_append, List.length_cons] at ih ⊢
      omega

private theorem parseParam_append (p : LLVMParam) (rest : List Char)
    (hwf : WellFormedParam p) (hni : NotIdentHead rest) :
    Parse.parseParam ((PP.ppParam p).toList ++ rest) = some (p, rest) := by
  unfold PP.ppParam
  simp only [str_append_toList, List.append_assoc, tl_spPct, List.cons_append, List.nil_append]
  simp only [Parse.parseParam]
  have hsuf : PP.ValidTypeSuffix
      ((if p.attrs.isEmpty then "" else " " ++ String.intercalate " " (p.attrs.map PP.ppAttr)).toList ++
        ' ' :: '%' :: (p.name.toList ++ rest)) := by
    cases ha : p.attrs with
    | nil => exact .spaceNeA '%' _ (by decide)
    | cons a as =>
      cases a <;> cases as <;> simp [str_intercalate_cons, str_append_toList, tl_sp, PP.ppAttr] <;>
        exact .spaceNeA _ _ (by decide)
  rw [parseTypeFull_append p.ty _ hsuf]
  simp only [Bind.bind, Option.bind]
  rw [parseParamAttrs_append p.attrs (p.name.toList ++ rest) _ (paramAttrs_len_le p.attrs (p.name.toList ++ rest))]
  simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
  rw [parseIdent_append p.name rest hwf hni]

private theorem parseParamsAux_step_done (f : Nat) (cs r1 : List Char) (p : LLVMParam)
    (hne : ∀ r, cs ≠ ')' :: r) (h : Parse.parseParam cs = some (p, ')' :: r1)) :
    Parse.parseParamsAux (f + 1) cs = some ([p], r1) := by
  cases cs with
  | nil => simp [Parse.parseParamsAux, h]
  | cons c cs =>
    by_cases hc : c = ')'
    · subst hc; exact absurd rfl (hne cs)
    · unfold Parse.parseParamsAux
      split
      · omega
      · rename_i r heq; injection heq with h1; exact absurd h1 hc
      · simp [h]

private theorem parseParamsAux_step_more (f : Nat) (cs r1 : List Char) (p : LLVMParam)
    (hne : ∀ r, cs ≠ ')' :: r) (h : Parse.parseParam cs = some (p, ',' :: ' ' :: r1)) :
    Parse.parseParamsAux (f + 1) cs =
      Option.bind (Parse.parseParamsAux f r1) (fun q => some (p :: q.1, q.2)) := by
  cases cs with
  | nil => simp [Parse.parseParamsAux, h]
  | cons c cs =>
    by_cases hc : c = ')'
    · subst hc; exact absurd rfl (hne cs)
    · conv => lhs; unfold Parse.parseParamsAux
      split
      · omega
      · rename_i r heq; injection heq with h1; exact absurd h1 hc
      · rename_i fuel' _ h1 _; injection h1 with hf; subst hf; simp [h]

private theorem parseParamsAux_append (ps : List LLVMParam) (rest : List Char)
    (fuel : Nat) (hf : ps.length < fuel) (hwf : ∀ p ∈ ps, WellFormedParam p) :
    Parse.parseParamsAux fuel
      ((String.intercalate ", " (ps.map PP.ppParam)).toList ++ ')' :: rest) =
      some (ps, rest) := by
  induction ps generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f => rfl
  | cons p ps ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hp0 := hwf p (List.mem_cons_self ..)
      have hps : ∀ q ∈ ps, WellFormedParam q := fun q hq => hwf q (List.mem_cons_of_mem _ hq)
      have hhd : ∀ t r, (PP.ppParam p).toList ++ t ≠ ')' :: r := by
        intro t r h
        have hc : (PP.ppParam p).toList = PP.typeChars p.ty ++
            ((if p.attrs.isEmpty then "" else " " ++ String.intercalate " " (p.attrs.map PP.ppAttr)) ++ " %" ++ p.name).toList := by
          simp [PP.ppParam, PP.ppType, str_append_toList, String.append_assoc]
        rw [hc, List.append_assoc] at h
        exact typeChars_head_ne_rp p.ty _ r h
      cases ps with
      | nil =>
        simp only [List.map_cons, List.map_nil, str_intercalate_cons]
        exact parseParamsAux_step_done f _ rest p (hhd (')' :: rest))
          (parseParam_append p (')' :: rest) hp0 (by simp [NotIdentHead, isIdentChar]))
      | cons q qs =>
        simp only [List.map_cons]
        rw [str_intercalate_cons2]
        simp only [str_append_toList, List.append_assoc]
        rw [parseParamsAux_step_more f _ _ p (hhd _)
          (by simpa only [tl_comma, List.cons_append, List.nil_append] using
            parseParam_append p _ hp0 (by simp [tl_comma, NotIdentHead, isIdentChar]))]
        have hrec := ih f (by simp at hf; omega) hps
        simp only [List.map_cons] at hrec
        rw [hrec]; rfl

private theorem params_len_le (ps : List LLVMParam) (rest : List Char) :
    ps.length < ((String.intercalate ", " (ps.map PP.ppParam)).toList ++ ')' :: rest).length + 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [List.map_cons, List.map_nil, str_intercalate_cons, PP.ppParam, str_append_toList,
        tl_spPct, List.length_append, List.length_cons, List.length_nil]
      omega
    | cons q qs =>
      simp only [List.map_cons, str_intercalate_cons, str_append_toList, tl_comma, List.length_append, List.length_cons] at ih ⊢
      omega

private theorem parseBlocksAux_append (bs : List LLVMBlock) (rest : List Char)
    (fuel : Nat) (hf : bs.length ≤ fuel) (hne : bs ≠ []) (hwf : ∀ b ∈ bs, WellFormedBlock b) :
    Parse.parseBlocksAux fuel
      ((String.intercalate "\n" (bs.map PP.ppBlock)).toList ++ '\n' :: '}' :: rest) =
      some (bs, rest) := by
  induction bs generalizing fuel with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have hb0 := hwf b (List.mem_cons_self ..)
      have hbs : ∀ x ∈ bs, WellFormedBlock x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
      cases bs with
      | nil =>
        simp only [List.map_cons, List.map_nil, str_intercalate_cons]
        unfold Parse.parseBlocksAux
        rw [parseBlock_append b ('}' :: rest) hb0]
        rfl
      | cons b2 bs2 =>
        have hb2 := hbs b2 (List.mem_cons_self ..)
        simp only [List.map_cons]
        rw [str_intercalate_cons2]
        simp only [str_append_toList, List.append_assoc,
          tl_nl, List.cons_append, List.nil_append]
        unfold Parse.parseBlocksAux
        rw [parseBlock_append b _ hb0]
        simp only [Bind.bind, Option.bind]
        have hneBrace : ∀ t r, (PP.ppBlock b2).toList ++ t ≠ '}' :: r := by
          intro t r h
          rcases hb2.1 with ⟨hnel, hall⟩
          cases hl : b2.label.toList with
          | nil => exact absurd hl hnel
          | cons c cs =>
            have hc := hall c (hl ▸ List.mem_cons_self ..)
            simp only [PP.ppBlock, str_append_toList, List.append_assoc, hl, List.cons_append] at h
            injection h with hc'
            subst hc'
            simp [isIdentChar] at hc
        split
        · rename_i r heq
          injection heq with _ h1
          cases bs2 with
          | nil =>
            simp only [List.map_nil, str_intercalate_cons] at h1
            exact False.elim (hneBrace _ r h1)
          | cons _ _ =>
            simp only [List.map_cons, str_intercalate_cons, str_append_toList, List.append_assoc] at h1
            exact False.elim (hneBrace _ r h1)
        · rename_i r heq
          injection heq with _ hr
          rw [← hr]
          have hrec := ih f (by simp at hf; omega) (by simp) hbs
          simp only [List.map_cons] at hrec
          rw [hrec]
        · rename_i h1 h2; exact absurd rfl (h2 _)

private theorem blocks_len_le (bs : List LLVMBlock) (rest : List Char) :
    bs.length ≤ ((String.intercalate "\n" (bs.map PP.ppBlock)).toList ++ '\n' :: '}' :: rest).length + 1 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [List.map_cons, List.map_nil, str_intercalate_cons, PP.ppBlock, str_append_toList,
        tl_colonNl, List.length_append, List.length_cons, List.length_nil]
      omega
    | cons b2 bs2 =>
      simp only [List.map_cons, str_intercalate_cons, str_append_toList, tl_nl, List.length_append, List.length_cons] at ih ⊢
      omega


private theorem parseFn_append (fn : LLVMFn) (rest : List Char) (hwf : WellFormedFn fn) :
    Parse.parseFn ((PP.ppFn fn).toList ++ rest) = some (fn, rest) := by
  rcases hwf with ⟨hname, hparams, hne, hblocks, hretD⟩
  have hret : fn.retExtAttr = none ∨ fn.retExtAttr = some .zeroext ∨ fn.retExtAttr = some .signext :=
    of_decide_eq_true hretD
  have h1 : (PP.ppFn fn).toList ++ rest =
      'd' :: 'e' :: 'f' :: 'i' :: 'n' :: 'e' :: ' ' ::
        ((PP.ppCC fn.cc).toList ++ ' ' ::
        ((PP.ppRetExtAttr fn.retExtAttr).toList ++ ((PP.ppType fn.retTy).toList ++ ' ' :: '@' ::
          (fn.name.toList ++ '(' :: ((String.intercalate ", " (fn.params.map PP.ppParam)).toList ++
            ')' :: ' ' :: '{' :: '\n' :: ((String.intercalate "\n" (fn.blocks.map PP.ppBlock)).toList ++ '\n' :: '}' :: rest)))))) := by
    simp only [PP.ppFn, str_append_toList, List.append_assoc, tl_define, tl_sp, tl_spAt, tl_lp, tl_rpOpenBr, tl_closeBr, List.cons_append, List.nil_append]
  rw [h1]
  simp only [Parse.parseFn]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseCC_append fn.cc _]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [retExtAttr_parse fn.retExtAttr fn.retTy _ hret]
  simp only []
  rw [parseTypeFull_append fn.retTy _ (.spaceNeA '@' _ (by decide))]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseIdent_append fn.name _ hname (by simp [NotIdentHead, isIdentChar])]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseParamsAux_append fn.params _ _ (params_len_le fn.params _) hparams]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseBlocksAux_append fn.blocks rest _ (blocks_len_le fn.blocks rest) hne hblocks]

private theorem parseExtAttrSuffix_at_rpar (r1 : List Char) :
    (Parse.parseExtAttrSuffix (')' :: r1)) = (none, ')' :: r1) := rfl

private theorem parseExtAttrSuffix_at_comma (r1 : List Char) :
    (Parse.parseExtAttrSuffix (',' :: ' ' :: r1)) = (none, ',' :: ' ' :: r1) := rfl

private theorem ppExtAttr_suffix_rpar (a : Option ParamAttr) (rest : List Char)
    (h : a = none ∨ a = some .zeroext ∨ a = some .signext) :
    Parse.parseExtAttrSuffix ((PP.ppExtAttr a).toList ++ ')' :: rest) = (a, ')' :: rest) := by
  rcases h with rfl | rfl | rfl
  · rfl
  · show Parse.parseExtAttrSuffix (" zeroext".toList ++ ')' :: rest) = _
    rw [tl_spZeroext]; rfl
  · show Parse.parseExtAttrSuffix (" signext".toList ++ ')' :: rest) = _
    rw [tl_spSignext]; rfl

private theorem ppExtAttr_suffix_comma (a : Option ParamAttr) (rest : List Char)
    (h : a = none ∨ a = some .zeroext ∨ a = some .signext) :
    Parse.parseExtAttrSuffix ((PP.ppExtAttr a).toList ++ ',' :: ' ' :: rest) = (a, ',' :: ' ' :: rest) := by
  rcases h with rfl | rfl | rfl
  · rfl
  · show Parse.parseExtAttrSuffix (" zeroext".toList ++ ',' :: ' ' :: rest) = _
    rw [tl_spZeroext]; rfl
  · show Parse.parseExtAttrSuffix (" signext".toList ++ ',' :: ' ' :: rest) = _
    rw [tl_spSignext]; rfl

private theorem parseExternParamTys_step_done (f : Nat) (cs r1 : List Char) (ty : LLVMType)
    (a : Option ParamAttr) (aRest : List Char)
    (hne : ∀ r, cs ≠ ')' :: r)
    (h : Parse.parseTypeFull cs = some (ty, aRest))
    (hsuf : Parse.parseExtAttrSuffix aRest = (a, ')' :: r1)) :
    Parse.parseExternParamTys (f + 1) cs = some (([ty], [a]), r1) := by
  cases cs with
  | nil => simp [Parse.parseExternParamTys, h, hsuf]
  | cons c cs =>
    by_cases hc : c = ')'
    · subst hc; exact absurd rfl (hne cs)
    · unfold Parse.parseExternParamTys
      split
      · omega
      · rename_i r heq; injection heq with h1; exact absurd h1 hc
      · simp [h, hsuf]

private theorem parseExternParamTys_step_more (f : Nat) (cs r1 : List Char) (ty : LLVMType)
    (a : Option ParamAttr) (aRest : List Char)
    (hne : ∀ r, cs ≠ ')' :: r)
    (h : Parse.parseTypeFull cs = some (ty, aRest))
    (hsuf : Parse.parseExtAttrSuffix aRest = (a, ',' :: ' ' :: r1)) :
    Parse.parseExternParamTys (f + 1) cs =
      Option.bind (Parse.parseExternParamTys f r1) (fun q => some ((ty :: q.1.1, a :: q.1.2), q.2)) := by
  cases cs with
  | nil => simp [Parse.parseExternParamTys, h, hsuf]
  | cons c cs =>
    by_cases hc : c = ')'
    · subst hc; exact absurd rfl (hne cs)
    · conv => lhs; unfold Parse.parseExternParamTys
      split
      · omega
      · rename_i r heq; injection heq with h1; exact absurd h1 hc
      · rename_i fuel' _ h1 _; injection h1 with hf; subst hf; simp [h, hsuf]

private theorem parseExternParams_append (tys : List LLVMType) (es : List (Option ParamAttr))
    (hlen : es.length = tys.length)
    (hes : ∀ a ∈ es, a = none ∨ a = some .zeroext ∨ a = some .signext)
    (rest : List Char) (fuel : Nat) (hf : tys.length < fuel) :
    Parse.parseExternParamTys fuel
      ((String.intercalate ", " ((tys.zip es).map (fun p => PP.ppType p.1 ++ PP.ppExtAttr p.2))).toList ++ ')' :: rest) =
      some ((tys, es), rest) := by
  induction tys generalizing es fuel with
  | nil =>
    have hesNil : es = [] := by cases es <;> simp_all
    subst hesNil
    cases fuel with
    | zero => omega
    | succ f => rfl
  | cons ty ts ih =>
    cases es with
    | nil => simp at hlen
    | cons a as =>
      cases fuel with
      | zero => omega
      | succ f =>
        have hhd : ∀ t r, (PP.ppType ty).toList ++ t ≠ ')' :: r := by
          intro t r hh
          have hc : (PP.ppType ty).toList = PP.typeChars ty := by simp [PP.ppType]
          rw [hc] at hh
          exact typeChars_head_ne_rp ty t r hh
        have ha : a = none ∨ a = some .zeroext ∨ a = some .signext :=
          hes a (by simp)
        have has : ∀ x ∈ as, x = none ∨ x = some .zeroext ∨ x = some .signext :=
          fun x hx => hes x (List.mem_cons_of_mem _ hx)
        cases hts : ts with
        | nil =>
          have hasNil : as = [] := by cases as <;> simp_all
          subst hasNil
          simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
            str_intercalate_cons, str_append_toList, List.append_assoc]
          exact parseExternParamTys_step_done f _ rest ty a ((PP.ppExtAttr a).toList ++ ')' :: rest)
            (hhd _)
            (parseTypeFull_append ty ((PP.ppExtAttr a).toList ++ ')' :: rest) (by
              rcases ha with rfl | rfl | rfl
              · simp only [PP.ppExtAttr]; exact .closeParen rest
              · simp [PP.ppExtAttr, tl_spZeroext, str_append_toList]; exact .spaceNeA 'z' _ (by decide)
              · simp [PP.ppExtAttr, tl_spSignext, str_append_toList]; exact .spaceNeA 's' _ (by decide)))
            (ppExtAttr_suffix_rpar a rest ha)
        | cons ty2 ts2 =>
          subst hts
          have hasPair : ∃ b bs, as = b :: bs := by
            cases as with
            | nil => simp at hlen
            | cons b bs => exact ⟨b, bs, rfl⟩
          rcases hasPair with ⟨b, bs, rfl⟩
          have hrec := ih (b :: bs) (by simp_all) (fun x hx => has x hx) f (by simp at hf; omega)
          simp only [List.zip_cons_cons, List.map_cons] at hrec ⊢
          rw [str_intercalate_cons2]
          simp only [str_append_toList, List.append_assoc, tl_comma, List.cons_append, List.nil_append]
          rw [parseExternParamTys_step_more f _ _ ty a
            ((PP.ppExtAttr a).toList ++ (',' :: ' ' :: ((String.intercalate ", "
              ((PP.ppType ty2 ++ PP.ppExtAttr b) :: (ts2.zip bs).map fun p => PP.ppType p.1 ++ PP.ppExtAttr p.2)).toList ++ ')' :: rest)))
            (fun r hh => hhd _ r hh)
            (parseTypeFull_append ty _ (by
              rcases ha with rfl | rfl | rfl
              · simp only [PP.ppExtAttr]; exact .comma _
              · simp [PP.ppExtAttr, tl_spZeroext, str_append_toList]; exact .spaceNeA 'z' _ (by decide)
              · simp [PP.ppExtAttr, tl_spSignext, str_append_toList]; exact .spaceNeA 's' _ (by decide)))
            (ppExtAttr_suffix_comma a _ ha)]
          rw [hrec]; rfl

private theorem externParams_len_le (tys : List LLVMType) (es : List (Option ParamAttr))
    (hlen : es.length = tys.length) (rest : List Char) :
    tys.length <
      ((String.intercalate ", " ((tys.zip es).map (fun p => PP.ppType p.1 ++ PP.ppExtAttr p.2))).toList ++
        ')' :: rest).length + 1 := by
  induction tys generalizing es with
  | nil => simp
  | cons ty ts ih =>
    cases es with
    | nil => simp at hlen
    | cons a as =>
      cases ts with
      | nil =>
        simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, str_intercalate_cons,
          List.length_append, List.length_cons, List.length_nil]
        omega
      | cons ty2 ts2 =>
        have hasPair : ∃ b bs, as = b :: bs := by
          cases as with | nil => simp at hlen | cons b bs => exact ⟨b, bs, rfl⟩
        rcases hasPair with ⟨b, bs, rfl⟩
        have hrec := ih (b :: bs) (by simp_all)
        simp only [List.zip_cons_cons, List.map_cons, str_intercalate_cons2, str_append_toList,
          List.length_append, List.length_cons] at hrec ⊢
        have hcomma : ", ".toList.length = 2 := rfl
        omega

private def extParams (e : LLVMExtern) : List (Option ParamAttr) :=
  (e.paramExtAttrs ++ List.replicate e.paramTys.length none).take e.paramTys.length

private theorem extParams_length (e : LLVMExtern)
    (h : e.paramExtAttrs = [] ∨ e.paramExtAttrs.length = e.paramTys.length) :
    (extParams e).length = e.paramTys.length := by
  unfold extParams
  rcases h with h | h
  · rw [h]; simp
  · simp [List.length_take, h]

private theorem zip_take_right (xs : List LLVMType) (ys : List (Option ParamAttr)) :
    xs.zip ys = xs.zip (ys.take xs.length) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simpa using ih ys

private theorem extParams_str (e : LLVMExtern) :
    (e.paramTys.zip (e.paramExtAttrs ++ List.replicate e.paramTys.length none)).map
      (fun p => PP.ppType p.1 ++ PP.ppExtAttr p.2) =
    (e.paramTys.zip (extParams e)).map (fun p => PP.ppType p.1 ++ PP.ppExtAttr p.2) := by
  simp only [extParams]
  rw [zip_take_right]

private theorem extParams_known (e : LLVMExtern)
    (h : ∀ a ∈ e.paramExtAttrs, a = none ∨ a = some .zeroext ∨ a = some .signext) :
    ∀ a ∈ extParams e, a = none ∨ a = some .zeroext ∨ a = some .signext := by
  intro a ha
  have hm : a ∈ e.paramExtAttrs ++ List.replicate e.paramTys.length none := by
    unfold extParams at ha
    exact List.mem_of_mem_take ha
  rcases List.mem_append.mp hm with h1 | h1
  · exact h a h1
  · have hnone : a = none := by
      simp only [List.mem_replicate] at h1
      exact h1.2
    exact Or.inl hnone

private theorem extParams_eq (e : LLVMExtern)
    (hlen : e.paramExtAttrs = [] ∨ e.paramExtAttrs.length = e.paramTys.length) :
    extParams e = if e.paramExtAttrs = [] then List.replicate e.paramTys.length none else e.paramExtAttrs := by
  rcases hlen with h | h
  · simp only [extParams, h, List.nil_append]
    rw [List.take_replicate]; simp [h]
  · have htake :
        (e.paramExtAttrs ++ List.replicate e.paramTys.length none).take e.paramTys.length =
          e.paramExtAttrs := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    unfold extParams
    rw [htake]
    by_cases hh : e.paramExtAttrs = []
    · rw [hh]
      have : e.paramTys.length = 0 := by rw [← h, hh]; rfl
      simp [this]
    · simp [hh]

private theorem extParams_parse (e : LLVMExtern)
    (hall : ¬ e.paramExtAttrs.all (fun a => a.isNone) ∨ e.paramExtAttrs = [])
    (hlen : e.paramExtAttrs = [] ∨ e.paramExtAttrs.length = e.paramTys.length) :
    (if e.paramTys.isEmpty then ([] : List (Option ParamAttr))
     else if (extParams e).all (fun a => a.isNone) then [] else extParams e) = e.paramExtAttrs := by
  rw [extParams_eq e hlen]
  rcases hlen with h | hl
  · rw [h]; cases e.paramTys with
    | nil => rfl
    | cons t ts => simp
  · cases hnn : e.paramTys with
    | nil =>
      have h0 : e.paramExtAttrs.length = 0 := by rw [hl, hnn]; rfl
      have : e.paramExtAttrs = [] := List.length_eq_zero_iff.mp h0
      simp only [this, hnn]
      rfl
    | cons t ts =>
      by_cases hh : e.paramExtAttrs = []
      · simp [hh]
      · simp only [hh, ↓reduceIte, List.isEmpty_cons]
        rcases hall with hall | hall
        · simp [hall]
        · exact absurd hall hh

private theorem parseExtern_append (e : LLVMExtern) (rest : List Char) (hwf : WellFormedExtern e) :
    Parse.parseExtern ((PP.ppExtern e).toList ++ rest) = some (e, rest) := by
  rcases hwf with ⟨hname, hretD, hesD, hallD, hlenD⟩
  have hret : e.retExtAttr = none ∨ e.retExtAttr = some .zeroext ∨ e.retExtAttr = some .signext :=
    of_decide_eq_true hretD
  have hes : ∀ a ∈ e.paramExtAttrs, a = none ∨ a = some .zeroext ∨ a = some .signext := of_decide_eq_true hesD
  have hall : ¬ e.paramExtAttrs.all (fun a => a.isNone) ∨ e.paramExtAttrs = [] := of_decide_eq_true hallD
  have hlen : e.paramExtAttrs = [] ∨ e.paramExtAttrs.length = e.paramTys.length := of_decide_eq_true hlenD
  have h1 : (PP.ppExtern e).toList ++ rest =
      'd' :: 'e' :: 'c' :: 'l' :: 'a' :: 'r' :: 'e' :: ' ' ::
        ((PP.ppRetExtAttr e.retExtAttr).toList ++
        ((PP.ppType e.retTy).toList ++ ' ' :: '@' :: (e.name.toList ++ '(' ::
          ((String.intercalate ", " ((e.paramTys.zip (e.paramExtAttrs ++ List.replicate e.paramTys.length none)).map
            fun p => PP.ppType p.1 ++ PP.ppExtAttr p.2)).toList ++ ')' :: rest)))) := by
    simp only [PP.ppExtern, str_append_toList, List.append_assoc, tl_declare, tl_spAt, tl_lp, tl_rp, List.cons_append, List.nil_append]
  rw [h1]
  simp only [Parse.parseExtern]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [retExtAttr_parse e.retExtAttr e.retTy _ hret]
  simp only []
  rw [parseTypeFull_append e.retTy _ (.spaceNeA '@' _ (by decide))]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [parseIdent_append e.name _ hname (by simp [NotIdentHead, isIdentChar])]
  simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
  rw [extParams_str e, parseExternParams_append e.paramTys (extParams e) (extParams_length e hlen)
    (extParams_known e hes) rest _ (externParams_len_le e.paramTys (extParams e) (extParams_length e hlen) rest)]
  simp only []
  rw [extParams_parse e hall hlen]

private theorem parseGlobal_append (g : LLVMGlobal) (rest : List Char)
    (hwf : WellFormedGlobal g)
    (hrest : rest = [] ∨ ∃ r, rest = '\n' :: r) :
    Parse.parseGlobal ((PP.ppGlobal g).toList ++ rest) = some (g, rest) := by
  rcases hwf with ⟨hname, hal, hinit⟩
  have hniR : NotIdentHead rest := by rcases hrest with rfl | ⟨_, rfl⟩ <;> simp [NotIdentHead, isIdentChar]
  have hndR : NotDigitHead rest := by rcases hrest with rfl | ⟨_, rfl⟩ <;> simp [NotDigitHead, isDigitChar]
  have hncR : NotCommaHead rest := by rcases hrest with rfl | ⟨_, rfl⟩ <;> simp [NotCommaHead]
  have hsufR : PP.ValidTypeSuffix ((PP.ppAlign g.align).toList ++ rest) := by
    by_cases hcond : (g.align != 0 && isPow2 g.align) = true
    · simp [PP.ppAlign, hcond, str_append_toList, tl_align]; exact .comma _
    · simp only [PP.ppAlign, hcond, Bool.false_eq_true, ↓reduceIte, tl_empty, List.nil_append]
      rcases hrest with rfl | ⟨r, rfl⟩
      · exact .nil
      · exact .newline r
  have hrestOp : NotIdentHead ((PP.ppAlign g.align).toList ++ rest) ∧
                 NotDigitHead ((PP.ppAlign g.align).toList ++ rest) := by
    by_cases hcond : (g.align != 0 && isPow2 g.align) = true
    · simp [PP.ppAlign, hcond, str_append_toList, tl_align, NotIdentHead, NotDigitHead, isIdentChar, isDigitChar]
    · simp [PP.ppAlign, hcond, tl_empty, hniR, hndR]
  cases hgi : g.init with
  | none =>
    simp only [hgi] at hinit
    have hlink : g.linkage = .external := hinit
    rcases g with ⟨name, ty, linkage, isConstant, init, align⟩
    simp only at hgi hlink hname hal hsufR hrestOp
    subst hgi; subst hlink
    have hglExt : ∀ xs, Parse.parseGlobalLinkage ('e' :: 'x' :: 't' :: 'e' :: 'r' :: 'n' :: 'a' :: 'l' :: ' ' :: xs) = ((.external, true), xs) := fun _ => rfl
    cases isConstant <;> (
      simp only [PP.ppGlobal, beq_self_eq_true, Bool.false_eq_true, Option.isNone_none, Bool.and_self, ↓reduceIte,
        str_append_toList, List.append_assoc, tl_at, tl_eq, tl_extSp, tl_constSp, tl_globSp,
        List.cons_append, List.nil_append]
      unfold Parse.parseGlobal
      simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
      rw [parseIdent_append name _ hname (by simp [NotIdentHead, isIdentChar])]
      simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte, hglExt]
      change Option.bind (Parse.parseTypeFull ((PP.ppType ty).toList ++ ((PP.ppAlign align).toList ++ rest))) _ = _
      rw [parseTypeFull_append ty _ hsufR]
      simp only [Option.bind]
      rw [parseAlign_append align rest hal hndR hncR])
  | some op =>
    simp only [hgi] at hinit
    rcases g with ⟨name, ty, linkage, isConstant, init, align⟩
    simp only at hgi hinit hname hal hrestOp
    subst hgi
    have hglPriv : ∀ xs, Parse.parseGlobalLinkage ('p' :: 'r' :: 'i' :: 'v' :: 'a' :: 't' :: 'e' :: ' ' :: xs) = ((.private_, false), xs) := fun _ => rfl
    have hglInt : ∀ xs, Parse.parseGlobalLinkage ('i' :: 'n' :: 't' :: 'e' :: 'r' :: 'n' :: 'a' :: 'l' :: ' ' :: xs) = ((.internal, false), xs) := fun _ => rfl
    have hglWeak : ∀ xs, Parse.parseGlobalLinkage ('w' :: 'e' :: 'a' :: 'k' :: '_' :: 'o' :: 'd' :: 'r' :: ' ' :: xs) = ((.weakOdr, false), xs) := fun _ => rfl
    have hglConst : ∀ xs, Parse.parseGlobalLinkage ('c' :: 'o' :: 'n' :: 's' :: 't' :: 'a' :: 'n' :: 't' :: ' ' :: xs) = ((.external, false), 'c' :: 'o' :: 'n' :: 's' :: 't' :: 'a' :: 'n' :: 't' :: ' ' :: xs) := fun _ => rfl
    have hglGlob : ∀ xs, Parse.parseGlobalLinkage ('g' :: 'l' :: 'o' :: 'b' :: 'a' :: 'l' :: ' ' :: xs) = ((.external, false), 'g' :: 'l' :: 'o' :: 'b' :: 'a' :: 'l' :: ' ' :: xs) := fun _ => rfl
    rcases op_head_ne_a ty op (wellFormedOp_toRaw ty op hinit) with ⟨c, cs, hca, hopc⟩
    have htsuf : PP.ValidTypeSuffix (' ' :: ((PP.ppVal op).toList ++ ((PP.ppAlign align).toList ++ rest))) := by
      rw [hopc, List.cons_append]; exact .spaceNeA c _ hca
    cases linkage <;> cases isConstant <;> (
      simp only [PP.ppGlobal, PP.ppLinkage, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        PP.ppTypedOperand, ppBareVal_eq_ppVal_of_wf ty op hinit,
        str_append_toList, List.append_assoc, tl_at, tl_eq, tl_sp, tl_empty,
        tl_extSp, tl_privSp, tl_intSp, tl_weakSp, tl_constSp, tl_globSp,
        List.cons_append, List.nil_append]
      unfold Parse.parseGlobal
      simp only [Parse.parseLit, beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind]
      rw [parseIdent_append name _ hname (by simp [NotIdentHead, isIdentChar])]
      simp only [Bind.bind, Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte,
        hglPriv, hglInt, hglWeak, hglConst, hglGlob]
      change Option.bind (Parse.parseTypeFull ((PP.ppType ty).toList ++ ' ' :: ((PP.ppVal op).toList ++ ((PP.ppAlign align).toList ++ rest)))) _ = _
      rw [parseTypeFull_append ty _ htsuf]
      simp only [Option.bind, Parse.parseLit, beq_self_eq_true, ↓reduceIte]
      rw [parseOp_raw_append ty op _ (wellFormedOp_toRaw ty op hinit) hrestOp.1 hrestOp.2]
      simp only [Option.bind]
      rw [parseAlign_append align rest hal hndR hncR]
      rfl)

private theorem parseGlobalsSec_append (gs : List LLVMGlobal) (tail : List Char)
    (fuel : Nat) (hf : gs.length < fuel)
    (hwf : ∀ g ∈ gs, WellFormedGlobal g)
    (htail : tail = [] ∨ ∃ r, tail = '\n' :: 'd' :: r) :
    Parse.parseGlobalsSec fuel ((String.join (gs.map fun g => "\n" ++ PP.ppGlobal g)).toList ++ tail) =
      some (gs, tail) := by
  induction gs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.map_nil, String.join, tl_empty, List.nil_append]
      rcases htail with rfl | ⟨r, rfl⟩ <;> rfl
  | cons g gs ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hg0 := hwf g (List.mem_cons_self ..)
      have hgs : ∀ x ∈ gs, WellFormedGlobal x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, String.join, List.foldl_cons, String.empty_append]
      rw [str_join_append]
      have hrestShape : ((String.join (gs.map fun g => "\n" ++ PP.ppGlobal g)).toList ++ tail) = [] ∨
          ∃ r, ((String.join (gs.map fun g => "\n" ++ PP.ppGlobal g)).toList ++ tail) = '\n' :: r := by
        cases gs with
        | nil =>
          rcases htail with rfl | ⟨r, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨'d' :: r, rfl⟩
        | cons g2 gs2 =>
          rw [List.map_cons, String.join, List.foldl_cons, String.empty_append, str_join_append]
          simp [str_append_toList, tl_nl]
      simp only [str_append_toList, List.append_assoc, tl_nl, List.cons_append, List.nil_append]
      have hheadAt : ∃ t, (PP.ppGlobal g).toList = '@' :: t := by
        simp only [PP.ppGlobal, str_append_toList, List.append_assoc, tl_at, List.cons_append, List.nil_append]
        exact ⟨_, rfl⟩
      rcases hheadAt with ⟨gt, hgt⟩
      rw [hgt, List.cons_append]
      simp only [Parse.parseGlobalsSec]
      rw [← List.cons_append, ← hgt]
      rw [parseGlobal_append g _ hg0 hrestShape]
      simp only [Bind.bind, Option.bind]
      rw [ih f (by simp at hf; omega) hgs]

private theorem parseExternsSec_append (es : List LLVMExtern) (tail : List Char)
    (fuel : Nat) (hf : es.length < fuel)
    (hwf : ∀ e ∈ es, WellFormedExtern e)
    (htail : tail = [] ∨ ∃ r, tail = '\n' :: 'd' :: 'e' :: 'f' :: 'i' :: 'n' :: 'e' :: ' ' :: r) :
    Parse.parseExternsSec fuel ((String.join (es.map fun e => "\n" ++ PP.ppExtern e)).toList ++ tail) =
      some (es, tail) := by
  induction es generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.map_nil, String.join, tl_empty, List.nil_append]
      rcases htail with rfl | ⟨r, rfl⟩ <;> rfl
  | cons e es ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have he0 := hwf e (List.mem_cons_self ..)
      have hes : ∀ x ∈ es, WellFormedExtern x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, String.join, List.foldl_cons, String.empty_append]
      rw [str_join_append]
      simp only [str_append_toList, List.append_assoc, tl_nl, List.cons_append, List.nil_append]
      have hhead : ∃ t, (PP.ppExtern e).toList = 'd' :: 'e' :: 'c' :: 'l' :: 'a' :: 'r' :: 'e' :: ' ' :: t := by
        simp only [PP.ppExtern, str_append_toList, List.append_assoc, tl_declare, List.cons_append, List.nil_append]
        exact ⟨_, rfl⟩
      rcases hhead with ⟨et, het⟩
      rw [het]
      simp only [List.cons_append]
      simp only [Parse.parseExternsSec]
      have hre : 'd' :: 'e' :: 'c' :: 'l' :: 'a' :: 'r' :: 'e' :: ' ' ::
          (et ++ ((String.join (es.map fun e => "\n" ++ PP.ppExtern e)).toList ++ tail)) =
          (PP.ppExtern e).toList ++ ((String.join (es.map fun e => "\n" ++ PP.ppExtern e)).toList ++ tail) := by
        rw [het]; simp [List.cons_append]
      rw [hre, parseExtern_append e _ he0]
      simp only [Bind.bind, Option.bind]
      rw [ih f (by simp at hf; omega) hes]

private theorem parseFnsSec_append (fns : List LLVMFn)
    (fuel : Nat) (hf : fns.length < fuel)
    (hwf : ∀ fn ∈ fns, WellFormedFn fn) :
    Parse.parseFnsSec fuel (String.join (fns.map fun fn => "\n" ++ PP.ppFn fn)).toList =
      some (fns, []) := by
  induction fns generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f => rfl
  | cons fn fns ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hf0 := hwf fn (List.mem_cons_self ..)
      have hfs : ∀ x ∈ fns, WellFormedFn x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, String.join, List.foldl_cons, String.empty_append]
      rw [str_join_append]
      simp only [str_append_toList, List.append_assoc, tl_nl, List.cons_append, List.nil_append]
      have hhead : ∃ t, (PP.ppFn fn).toList = 'd' :: 'e' :: 'f' :: 'i' :: 'n' :: 'e' :: ' ' :: t := by
        simp only [PP.ppFn, str_append_toList, List.append_assoc, tl_define, List.cons_append, List.nil_append]
        exact ⟨_, rfl⟩
      rcases hhead with ⟨ft, hft⟩
      rw [hft]
      simp only [List.cons_append]
      simp only [Parse.parseFnsSec]
      have hre : 'd' :: 'e' :: 'f' :: 'i' :: 'n' :: 'e' :: ' ' ::
          (ft ++ (String.join (fns.map fun fn => "\n" ++ PP.ppFn fn)).toList) =
          (PP.ppFn fn).toList ++ (String.join (fns.map fun fn => "\n" ++ PP.ppFn fn)).toList := by
        rw [hft]; simp [List.cons_append]
      rw [hre, parseFn_append fn _ hf0]
      simp only [Bind.bind, Option.bind]
      rw [ih f (by simp at hf; omega) hfs]

private theorem sec_len_le {α : Type} (xs : List α) (f : α → String) (tail : List Char) :
    xs.length < ((String.join (xs.map fun x => "\n" ++ f x)).toList ++ tail).length + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, String.join, List.foldl_cons, String.empty_append]
    rw [str_join_append]
    simp only [str_append_toList, tl_nl, List.length_append, List.length_cons] at ih ⊢
    omega

/-- **Spec Card L4-2 (`ppModule_roundtrip`)**: For every `WellFormed` `LLVMModule`,
parsing the output of `PP.ppModule m` with `parseModule` recovers `some m` exactly. -/
theorem ppModule_roundtrip (m : LLVMModule) (hwf : WellFormed m) :
    parseModule (PP.ppModule m) = some m := by
  rcases hwf with ⟨hdl, htr, hgs, hes, hfns⟩
  have hmodStr : PP.ppModule m =
      "target datalayout = \"" ++ m.dataLayout ++ "\"\ntarget triple = \"" ++ m.triple ++ "\"" ++
        String.join (m.globals.map fun g => "\n" ++ PP.ppGlobal g) ++
        String.join (m.externs.map fun e => "\n" ++ PP.ppExtern e) ++
        String.join (m.fns.map fun fn => "\n" ++ PP.ppFn fn) := by
    unfold PP.ppModule
    simp only [List.cons_append, List.nil_append]
    rw [intercalate_nl_cons_tail, List.map_cons, str_join_cons, join_nl_append, join_nl_append]
    simp only [List.map_map, Function.comp_def, String.append_assoc]
    rw [← @String.append_assoc "\"" "\n", ← @String.append_assoc ("\"" ++ "\n") "target triple = \""]
    rfl
  unfold parseModule Parse.parseModuleChars
  rw [hmodStr]
  simp only [str_append_toList, List.append_assoc]
  rw [parseLit_append "target datalayout = \"".toList _]
  simp only [Bind.bind, Option.bind]
  have hq1 : ("\"\ntarget triple = \"".toList) = '"' :: "\ntarget triple = \"".toList := rfl
  rw [hq1, List.cons_append]
  rw [parseHeaderStr_append m.dataLayout _ hdl]
  simp only [Bind.bind, Option.bind]
  rw [parseLit_append "\ntarget triple = \"".toList _]
  simp only [Bind.bind, Option.bind]
  have hq2 : "\"".toList = ['"'] := rfl
  rw [hq2, List.cons_append, List.nil_append]
  rw [parseHeaderStr_append m.triple _ htr]
  simp only [Bind.bind, Option.bind]
  let fnsCs := (String.join (m.fns.map fun fn => "\n" ++ PP.ppFn fn)).toList
  let esCs := (String.join (m.externs.map fun e => "\n" ++ PP.ppExtern e)).toList
  have htailG : esCs ++ fnsCs = [] ∨ ∃ r, esCs ++ fnsCs = '\n' :: 'd' :: r := by
    cases hes' : m.externs with
    | nil =>
      cases hfs' : m.fns with
      | nil => exact Or.inl (by simp [esCs, fnsCs, hes', hfs', String.join, tl_empty])
      | cons fn fns =>
        right
        dsimp only [esCs, fnsCs]
        rw [hes', hfs']
        simp only [List.map_nil, List.map_cons, String.join, List.foldl_nil,
          List.foldl_cons, String.empty_append, tl_empty, List.nil_append]
        rw [str_join_append]
        simp only [PP.ppFn, str_append_toList, List.append_assoc, tl_nl, tl_define, List.cons_append, List.nil_append]
        exact ⟨_, rfl⟩
    | cons e es =>
      right
      dsimp only [esCs]
      rw [hes']
      simp only [List.map_cons, String.join, List.foldl_cons, String.empty_append]
      rw [str_join_append]
      simp only [PP.ppExtern, str_append_toList, List.append_assoc, tl_nl, tl_declare, List.cons_append, List.nil_append]
      exact ⟨_, rfl⟩
  have htailE : fnsCs = [] ∨ ∃ r, fnsCs = '\n' :: 'd' :: 'e' :: 'f' :: 'i' :: 'n' :: 'e' :: ' ' :: r := by
    cases hfs' : m.fns with
    | nil => exact Or.inl (by simp [fnsCs, hfs', String.join, tl_empty])
    | cons fn fns =>
      right
      simp only [fnsCs, hfs', List.map_cons, String.join, List.foldl_cons, String.empty_append]
      rw [str_join_append]
      simp only [PP.ppFn, str_append_toList, List.append_assoc, tl_nl, tl_define, List.cons_append, List.nil_append]
      exact ⟨_, rfl⟩
  have hgsLen := sec_len_le m.globals PP.ppGlobal (esCs ++ fnsCs)
  rw [parseGlobalsSec_append m.globals (esCs ++ fnsCs) _ hgsLen hgs htailG]
  simp only [Bind.bind, Option.bind]
  have hesLen := sec_len_le m.externs PP.ppExtern fnsCs
  rw [parseExternsSec_append m.externs fnsCs _ hesLen hes htailE]
  simp only [Bind.bind, Option.bind]
  have hfnsLen : m.fns.length < fnsCs.length + 1 := by
    simpa [fnsCs, List.append_nil] using sec_len_le m.fns PP.ppFn []
  rw [parseFnsSec_append m.fns _ hfnsLen hfns]

/-- **Accumulator-fused printer roundtrip**: since `ppModuleFast_eq` proves the fused
printer emits the exact same text as `PP.ppModule`, `parseModule (ppModuleFast m)`
recovers `some m` on every `WellFormed` module. -/
theorem ppModuleFast_roundtrip (m : LLVMModule) (hwf : WellFormed m) :
    parseModule (ppModuleFast m) = some m := by
  rw [ppModuleFast_eq m]
  exact ppModule_roundtrip m hwf

/-- Text-equality corollary: the fused printer and the reference printer agree on all modules. -/
theorem ppModuleFast_eq_ppModule (m : LLVMModule) : ppModuleFast m = PP.ppModule m :=
  ppModuleFast_eq m

end LeanNative.Backend.LLVMAst
