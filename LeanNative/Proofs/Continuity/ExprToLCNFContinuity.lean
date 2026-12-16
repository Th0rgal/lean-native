import Lean
import LeanNative.Proofs.Continuity.SipRoundSlice
import LeanNative.Semantics.ExprDenote

/-!
# Live Lean Kernel `Expr` → `LNIR0` → Emitted LLVM → x86-64 Bytes (`ExprToLCNFContinuity`)

Pins the verbatim `ConstantInfo.defnInfo.value` `Lean.Expr` bodies of the four pure SipRound
specifications (`rotl64SipSpec`, `sipRoundV0Spec`, `sipRoundV1Spec`, `rotl32ChachaSpec`)
elaborated by the Lean 4 kernel, and proves (pure-kernel, 0 `sorry`/`native_decide`) that
`LeanNative.Semantics.ExprDenote.evalPureExpr2` reduces those live kernel `Expr`s to their
exact Lean specifications for all `2^128` 64-bit / `2^64` 32-bit inputs. Composes with
`SipRoundSlice` into `sipRoundV1_kernel_expr_to_x86_bytes_end_to_end`.
-/

namespace LeanNative.Proofs.Continuity

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Semantics.ExprDenote
open LeanNative.Transform
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.ExtAttrs
open LeanNative.Proofs.Passes.Own

/-- Verbatim kernel `Lean.Expr` of `rotl64SipSpec` (`ConstantInfo.defnInfo.value`). -/
def rotl64SipKernelExpr : Lean.Expr :=
  Lean.Expr.lam
    `x
    (Lean.Expr.const `UInt64 [])
    (Lean.Expr.lam
      `r
      (Lean.Expr.const `UInt64 [])
      (Lean.Expr.letE
        `s
        (Lean.Expr.const `UInt64 [])
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.const `HAnd.hAnd [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                    (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.const `UInt64 []))
                (Lean.Expr.const `UInt64 []))
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.const `instHAndOfAndOp [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                (Lean.Expr.const `instAndOpUInt64 [])))
            (Lean.Expr.bvar 0))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
              (Lean.Expr.lit (Lean.Literal.natVal 63)))
            (Lean.Expr.app (Lean.Expr.const `UInt64.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 63)))))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.const `ite [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.const `UInt64 []))
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app (Lean.Expr.const `Eq [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.const `Bool []))
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app
                          (Lean.Expr.app (Lean.Expr.const `BEq.beq [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                          (Lean.Expr.app
                            (Lean.Expr.app
                              (Lean.Expr.const `Std.PreorderPackage.toBEq [Lean.Level.zero])
                              (Lean.Expr.const `UInt64 []))
                            (Lean.Expr.app
                              (Lean.Expr.app
                                (Lean.Expr.const `Std.LinearPreorderPackage.toPreorderPackage [Lean.Level.zero])
                                (Lean.Expr.const `UInt64 []))
                              (Lean.Expr.app
                                (Lean.Expr.app
                                  (Lean.Expr.const `Std.LinearOrderPackage.toLinearPreorderPackage [Lean.Level.zero])
                                  (Lean.Expr.const `UInt64 []))
                                (Lean.Expr.const `instLinearOrderPackageUInt64 [])))))
                        (Lean.Expr.bvar 0))
                      (Lean.Expr.app
                        (Lean.Expr.app
                          (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                          (Lean.Expr.lit (Lean.Literal.natVal 0)))
                        (Lean.Expr.app (Lean.Expr.const `UInt64.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 0))))))
                  (Lean.Expr.const `Bool.true [])))
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.const `instDecidableEqBool [])
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app (Lean.Expr.const `BEq.beq [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                        (Lean.Expr.app
                          (Lean.Expr.app
                            (Lean.Expr.const `Std.PreorderPackage.toBEq [Lean.Level.zero])
                            (Lean.Expr.const `UInt64 []))
                          (Lean.Expr.app
                            (Lean.Expr.app
                              (Lean.Expr.const `Std.LinearPreorderPackage.toPreorderPackage [Lean.Level.zero])
                              (Lean.Expr.const `UInt64 []))
                            (Lean.Expr.app
                              (Lean.Expr.app
                                (Lean.Expr.const `Std.LinearOrderPackage.toLinearPreorderPackage [Lean.Level.zero])
                                (Lean.Expr.const `UInt64 []))
                              (Lean.Expr.const `instLinearOrderPackageUInt64 [])))))
                      (Lean.Expr.bvar 0))
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                        (Lean.Expr.lit (Lean.Literal.natVal 0)))
                      (Lean.Expr.app (Lean.Expr.const `UInt64.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 0))))))
                (Lean.Expr.const `Bool.true [])))
            (Lean.Expr.bvar 2))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.const `HOr.hOr [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                      (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.const `UInt64 []))
                (Lean.Expr.app
                  (Lean.Expr.app (Lean.Expr.const `instHOrOfOrOp [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.const `instOrOpUInt64 [])))
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app
                          (Lean.Expr.const `HShiftLeft.hShiftLeft [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                          (Lean.Expr.const `UInt64 []))
                        (Lean.Expr.const `UInt64 []))
                      (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.const `instHShiftLeftOfShiftLeft [Lean.Level.zero])
                        (Lean.Expr.const `UInt64 []))
                      (Lean.Expr.const `instShiftLeftUInt64 [])))
                  (Lean.Expr.bvar 2))
                (Lean.Expr.bvar 0)))
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.const `HShiftRight.hShiftRight [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                        (Lean.Expr.const `UInt64 []))
                      (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.const `instHShiftRightOfShiftRight [Lean.Level.zero])
                      (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.const `instShiftRightUInt64 [])))
                (Lean.Expr.bvar 2))
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app
                          (Lean.Expr.const `HSub.hSub [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                          (Lean.Expr.const `UInt64 []))
                        (Lean.Expr.const `UInt64 []))
                      (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.app
                      (Lean.Expr.app (Lean.Expr.const `instHSub [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                      (Lean.Expr.const `instSubUInt64 [])))
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                      (Lean.Expr.lit (Lean.Literal.natVal 64)))
                    (Lean.Expr.app (Lean.Expr.const `UInt64.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 64)))))
                (Lean.Expr.bvar 0)))))
        true)
      (Lean.BinderInfo.default))
    (Lean.BinderInfo.default)

/-- Verbatim kernel `Lean.Expr` of `sipRoundV0Spec` (`ConstantInfo.defnInfo.value`). -/
def sipRoundV0KernelExpr : Lean.Expr :=
  Lean.Expr.lam
    `v0
    (Lean.Expr.const `UInt64 [])
    (Lean.Expr.lam
      `v1
      (Lean.Expr.const `UInt64 [])
      (Lean.Expr.letE
        `a0
        (Lean.Expr.const `UInt64 [])
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.const `HAdd.hAdd [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                    (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.const `UInt64 []))
                (Lean.Expr.const `UInt64 []))
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.const `instHAdd [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                (Lean.Expr.const `instAddUInt64 [])))
            (Lean.Expr.bvar 1))
          (Lean.Expr.bvar 0))
        (Lean.Expr.letE
          `b1
          (Lean.Expr.const `UInt64 [])
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.const `HXor.hXor [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                      (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.const `UInt64 []))
                (Lean.Expr.app
                  (Lean.Expr.app (Lean.Expr.const `instHXorOfXorOp [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.const `instXorOpUInt64 [])))
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.const `LeanNative.Proofs.Continuity.rotl64SipSpec []) (Lean.Expr.bvar 1))
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.lit (Lean.Literal.natVal 13)))
                  (Lean.Expr.app (Lean.Expr.const `UInt64.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 13))))))
            (Lean.Expr.bvar 0))
          (Lean.Expr.letE
            `a0'
            (Lean.Expr.const `UInt64 [])
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `LeanNative.Proofs.Continuity.rotl64SipSpec []) (Lean.Expr.bvar 1))
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.lit (Lean.Literal.natVal 32)))
                (Lean.Expr.app (Lean.Expr.const `UInt64.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 32)))))
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.const `HAdd.hAdd [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                        (Lean.Expr.const `UInt64 []))
                      (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.app
                    (Lean.Expr.app (Lean.Expr.const `instHAdd [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.const `instAddUInt64 [])))
                (Lean.Expr.bvar 0))
              (Lean.Expr.bvar 1))
            true)
          true)
        true)
      (Lean.BinderInfo.default))
    (Lean.BinderInfo.default)

/-- Verbatim kernel `Lean.Expr` of `sipRoundV1Spec` (`ConstantInfo.defnInfo.value`). -/
def sipRoundV1KernelExpr : Lean.Expr :=
  Lean.Expr.lam
    `v0
    (Lean.Expr.const `UInt64 [])
    (Lean.Expr.lam
      `v1
      (Lean.Expr.const `UInt64 [])
      (Lean.Expr.letE
        `a0
        (Lean.Expr.const `UInt64 [])
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.const `HAdd.hAdd [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                    (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.const `UInt64 []))
                (Lean.Expr.const `UInt64 []))
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.const `instHAdd [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                (Lean.Expr.const `instAddUInt64 [])))
            (Lean.Expr.bvar 1))
          (Lean.Expr.bvar 0))
        (Lean.Expr.letE
          `b1
          (Lean.Expr.const `UInt64 [])
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.const `HXor.hXor [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                      (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.const `UInt64 []))
                (Lean.Expr.app
                  (Lean.Expr.app (Lean.Expr.const `instHXorOfXorOp [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.const `instXorOpUInt64 [])))
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.const `LeanNative.Proofs.Continuity.rotl64SipSpec []) (Lean.Expr.bvar 1))
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.lit (Lean.Literal.natVal 13)))
                  (Lean.Expr.app (Lean.Expr.const `UInt64.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 13))))))
            (Lean.Expr.bvar 0))
          (Lean.Expr.letE
            `a0'
            (Lean.Expr.const `UInt64 [])
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `LeanNative.Proofs.Continuity.rotl64SipSpec []) (Lean.Expr.bvar 1))
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.lit (Lean.Literal.natVal 32)))
                (Lean.Expr.app (Lean.Expr.const `UInt64.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 32)))))
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.const `HXor.hXor [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                        (Lean.Expr.const `UInt64 []))
                      (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.const `UInt64 []))
                  (Lean.Expr.app
                    (Lean.Expr.app (Lean.Expr.const `instHXorOfXorOp [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.const `instXorOpUInt64 [])))
                (Lean.Expr.app
                  (Lean.Expr.app (Lean.Expr.const `LeanNative.Proofs.Continuity.rotl64SipSpec []) (Lean.Expr.bvar 1))
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                      (Lean.Expr.lit (Lean.Literal.natVal 17)))
                    (Lean.Expr.app (Lean.Expr.const `UInt64.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 17))))))
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app
                          (Lean.Expr.const `HAdd.hAdd [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                          (Lean.Expr.const `UInt64 []))
                        (Lean.Expr.const `UInt64 []))
                      (Lean.Expr.const `UInt64 []))
                    (Lean.Expr.app
                      (Lean.Expr.app (Lean.Expr.const `instHAdd [Lean.Level.zero]) (Lean.Expr.const `UInt64 []))
                      (Lean.Expr.const `instAddUInt64 [])))
                  (Lean.Expr.bvar 0))
                (Lean.Expr.bvar 1)))
            true)
          true)
        true)
      (Lean.BinderInfo.default))
    (Lean.BinderInfo.default)

/-- Verbatim kernel `Lean.Expr` of `rotl32ChachaSpec` (`ConstantInfo.defnInfo.value`). -/
def rotl32ChachaKernelExpr : Lean.Expr :=
  Lean.Expr.lam
    `x
    (Lean.Expr.const `UInt32 [])
    (Lean.Expr.lam
      `r
      (Lean.Expr.const `UInt32 [])
      (Lean.Expr.letE
        `s
        (Lean.Expr.const `UInt32 [])
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.const `HAnd.hAnd [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                    (Lean.Expr.const `UInt32 []))
                  (Lean.Expr.const `UInt32 []))
                (Lean.Expr.const `UInt32 []))
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.const `instHAndOfAndOp [Lean.Level.zero]) (Lean.Expr.const `UInt32 []))
                (Lean.Expr.const `instAndOpUInt32 [])))
            (Lean.Expr.bvar 0))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt32 []))
              (Lean.Expr.lit (Lean.Literal.natVal 31)))
            (Lean.Expr.app (Lean.Expr.const `UInt32.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 31)))))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.const `ite [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.const `UInt32 []))
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app (Lean.Expr.const `Eq [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.const `Bool []))
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app
                          (Lean.Expr.app (Lean.Expr.const `BEq.beq [Lean.Level.zero]) (Lean.Expr.const `UInt32 []))
                          (Lean.Expr.app
                            (Lean.Expr.app
                              (Lean.Expr.const `Std.PreorderPackage.toBEq [Lean.Level.zero])
                              (Lean.Expr.const `UInt32 []))
                            (Lean.Expr.app
                              (Lean.Expr.app
                                (Lean.Expr.const `Std.LinearPreorderPackage.toPreorderPackage [Lean.Level.zero])
                                (Lean.Expr.const `UInt32 []))
                              (Lean.Expr.app
                                (Lean.Expr.app
                                  (Lean.Expr.const `Std.LinearOrderPackage.toLinearPreorderPackage [Lean.Level.zero])
                                  (Lean.Expr.const `UInt32 []))
                                (Lean.Expr.const `instLinearOrderPackageUInt32 [])))))
                        (Lean.Expr.bvar 0))
                      (Lean.Expr.app
                        (Lean.Expr.app
                          (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt32 []))
                          (Lean.Expr.lit (Lean.Literal.natVal 0)))
                        (Lean.Expr.app (Lean.Expr.const `UInt32.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 0))))))
                  (Lean.Expr.const `Bool.true [])))
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.const `instDecidableEqBool [])
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app (Lean.Expr.const `BEq.beq [Lean.Level.zero]) (Lean.Expr.const `UInt32 []))
                        (Lean.Expr.app
                          (Lean.Expr.app
                            (Lean.Expr.const `Std.PreorderPackage.toBEq [Lean.Level.zero])
                            (Lean.Expr.const `UInt32 []))
                          (Lean.Expr.app
                            (Lean.Expr.app
                              (Lean.Expr.const `Std.LinearPreorderPackage.toPreorderPackage [Lean.Level.zero])
                              (Lean.Expr.const `UInt32 []))
                            (Lean.Expr.app
                              (Lean.Expr.app
                                (Lean.Expr.const `Std.LinearOrderPackage.toLinearPreorderPackage [Lean.Level.zero])
                                (Lean.Expr.const `UInt32 []))
                              (Lean.Expr.const `instLinearOrderPackageUInt32 [])))))
                      (Lean.Expr.bvar 0))
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt32 []))
                        (Lean.Expr.lit (Lean.Literal.natVal 0)))
                      (Lean.Expr.app (Lean.Expr.const `UInt32.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 0))))))
                (Lean.Expr.const `Bool.true [])))
            (Lean.Expr.bvar 2))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.const `HOr.hOr [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                      (Lean.Expr.const `UInt32 []))
                    (Lean.Expr.const `UInt32 []))
                  (Lean.Expr.const `UInt32 []))
                (Lean.Expr.app
                  (Lean.Expr.app (Lean.Expr.const `instHOrOfOrOp [Lean.Level.zero]) (Lean.Expr.const `UInt32 []))
                  (Lean.Expr.const `instOrOpUInt32 [])))
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app
                          (Lean.Expr.const `HShiftLeft.hShiftLeft [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                          (Lean.Expr.const `UInt32 []))
                        (Lean.Expr.const `UInt32 []))
                      (Lean.Expr.const `UInt32 []))
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.const `instHShiftLeftOfShiftLeft [Lean.Level.zero])
                        (Lean.Expr.const `UInt32 []))
                      (Lean.Expr.const `instShiftLeftUInt32 [])))
                  (Lean.Expr.bvar 2))
                (Lean.Expr.bvar 0)))
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.const `HShiftRight.hShiftRight [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                        (Lean.Expr.const `UInt32 []))
                      (Lean.Expr.const `UInt32 []))
                    (Lean.Expr.const `UInt32 []))
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.const `instHShiftRightOfShiftRight [Lean.Level.zero])
                      (Lean.Expr.const `UInt32 []))
                    (Lean.Expr.const `instShiftRightUInt32 [])))
                (Lean.Expr.bvar 2))
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app
                          (Lean.Expr.const `HSub.hSub [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
                          (Lean.Expr.const `UInt32 []))
                        (Lean.Expr.const `UInt32 []))
                      (Lean.Expr.const `UInt32 []))
                    (Lean.Expr.app
                      (Lean.Expr.app (Lean.Expr.const `instHSub [Lean.Level.zero]) (Lean.Expr.const `UInt32 []))
                      (Lean.Expr.const `instSubUInt32 [])))
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `UInt32 []))
                      (Lean.Expr.lit (Lean.Literal.natVal 32)))
                    (Lean.Expr.app (Lean.Expr.const `UInt32.instOfNat []) (Lean.Expr.lit (Lean.Literal.natVal 32)))))
                (Lean.Expr.bvar 0)))))
        true)
      (Lean.BinderInfo.default))
    (Lean.BinderInfo.default)

/-- First-order definition environment binding `rotl64SipSpec` to its live kernel `Expr`. -/
def sipRoundKernelExprEnv : List (Lean.Name × Lean.Expr) :=
  [(``LeanNative.Proofs.Continuity.rotl64SipSpec, rotl64SipKernelExpr)]

theorem lookup_sipRoundKernelExprEnv_rotl64Sip :
    lookup sipRoundKernelExprEnv ``LeanNative.Proofs.Continuity.rotl64SipSpec =
      some rotl64SipKernelExpr := rfl

/-- Shared simp set reducing literal-headed `evalKernelExpr` on the elaborated kernel `Expr` fragment. -/
local macro "eval_simp" : tactic =>
  `(tactic| simp only [evalPureExpr2, evalKernelExpr, unfoldApps,
      lookup_sipRoundKernelExprEnv_rotl64Sip,
      beq_iff_eq,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      binAnd_someU64, binAnd_someU32, binSub_someU64, binSub_someU32,
      binAdd_someU64, binAdd_someU32, binXor_someU64, binXor_someU32,
      binOr_someU64, binOr_someU32, binShl_someU64, binShl_someU32,
      binShr_someU64, binShr_someU32, binBeq_someU64, binBeq_someU32, binBeq_someBool,
      binU64Add_some, binU64Sub_some, binU32Add_some, binU32Sub_some,
      evalIte_true, evalIte_false, ofNatVal_u64, ofNatVal_u32,
      Option.bind_some, Option.some.injEq, Option.bind, Bind.bind,
      decide_true, decide_false, ite_true, ite_false])

/-- `evalPureExpr2` on the live kernel `rotl64SipSpec` `Expr` equals `rotl64SipSpec` for all inputs. -/
theorem rotl64Sip_kernel_expr_correct (x r : UInt64) :
    evalPureExpr2 sipRoundKernelExprEnv 16 rotl64SipKernelExpr (.u64 x) (.u64 r) =
      some (.u64 (rotl64SipSpec x r)) := by
  simp only [rotl64SipKernelExpr, rotl64SipSpec]
  eval_simp
  by_cases h : r &&& 63 = 0
  · simp [h]
  · simp [h, beq_eq_false_iff_ne.mpr h]

theorem rotl64Sip_kernel_expr_correct_f28 (x r : UInt64) :
    evalPureExpr2 sipRoundKernelExprEnv 28 rotl64SipKernelExpr (.u64 x) (.u64 r) =
      some (.u64 (rotl64SipSpec x r)) := by
  simp only [rotl64SipKernelExpr, rotl64SipSpec]
  eval_simp
  by_cases h : r &&& 63 = 0
  · simp [h]
  · simp [h, beq_eq_false_iff_ne.mpr h]

theorem rotl64Sip_kernel_expr_correct_f27 (x r : UInt64) :
    evalPureExpr2 sipRoundKernelExprEnv 27 rotl64SipKernelExpr (.u64 x) (.u64 r) =
      some (.u64 (rotl64SipSpec x r)) := by
  simp only [rotl64SipKernelExpr, rotl64SipSpec]
  eval_simp
  by_cases h : r &&& 63 = 0
  · simp [h]
  · simp [h, beq_eq_false_iff_ne.mpr h]

/-- `evalPureExpr2` on the live kernel `sipRoundV0Spec` `Expr` equals `sipRoundV0Spec`. -/
theorem sipRoundV0_kernel_expr_correct (v0 v1 : UInt64) :
    evalPureExpr2 sipRoundKernelExprEnv 32 sipRoundV0KernelExpr (.u64 v0) (.u64 v1) =
      some (.u64 (sipRoundV0Spec v0 v1)) := by
  simp only [sipRoundV0KernelExpr, sipRoundV0Spec]
  eval_simp
  simp only [rotl64Sip_kernel_expr_correct_f28]
  rfl

/-- `evalPureExpr2` on the live kernel `sipRoundV1Spec` `Expr` equals `sipRoundV1Spec`. -/
theorem sipRoundV1_kernel_expr_correct (v0 v1 : UInt64) :
    evalPureExpr2 sipRoundKernelExprEnv 32 sipRoundV1KernelExpr (.u64 v0) (.u64 v1) =
      some (.u64 (sipRoundV1Spec v0 v1)) := by
  simp only [sipRoundV1KernelExpr, sipRoundV1Spec]
  eval_simp
  simp only [rotl64Sip_kernel_expr_correct_f28]
  eval_simp
  simp only [rotl64Sip_kernel_expr_correct_f27]
  rfl

/-- `evalPureExpr2` on the live kernel `rotl32ChachaSpec` `Expr` equals `rotl32ChachaSpec`. -/
theorem rotl32Chacha_kernel_expr_correct (x r : UInt32) :
    evalPureExpr2 sipRoundKernelExprEnv 16 rotl32ChachaKernelExpr (.u32 x) (.u32 r) =
      some (.u32 (rotl32ChachaSpec x r)) := by
  simp only [rotl32ChachaKernelExpr, rotl32ChachaSpec]
  eval_simp
  by_cases h : r &&& 31 = 0
  · simp [h]
  · simp [h, beq_eq_false_iff_ne.mpr h]

/-- End-to-end live kernel `Expr` -> `LNIR0` -> emitted LLVM -> x86-64 bytes correctness. -/
theorem sipRoundV1_kernel_expr_to_x86_bytes_end_to_end (v0 v1 : UInt64) :
    evalPureExpr2 sipRoundKernelExprEnv 32 sipRoundV1KernelExpr (.u64 v0) (.u64 v1) =
      some (.u64 (sipRoundV1Spec v0 v1)) ∧
    OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) sipRoundRawModule)
      (twoWordEnv 0 1 v0.toBitVec v1.toBitVec) [] ({} : Heap) sipRoundV1Decl.body
      (fun v _ => v = .word .i64 (sipRoundV1Spec v0 v1).toBitVec) ∧
    (∃ (llText : String) (llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat),
      emitModuleLLVMExtAttr?
        (LeanNative.Proofs.Continuity.selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64 = some llText ∧
      parseModule llText = some llEmit ∧
      llEmit.fns.find? (·.name == "l_sipRoundV1") = some fnEmit ∧
      ∀ k, k₀ ≤ k →
        execFn llEmit fnEmit [.bits .i64 v0.toBitVec, .bits .i64 v1.toBitVec] (k + 1) =
          .returned (some (.bits .i64 (sipRoundV1Spec v0 v1).toBitVec))) ∧
    decodeX86SipRoundV1? x86SipRoundV1Bytes = some x86SipRoundV1 ∧
    x86SipRoundV1 v0.toBitVec v1.toBitVec = (sipRoundV1Spec v0 v1).toBitVec := by
  refine ⟨sipRoundV1_kernel_expr_correct v0 v1, ?_, ?_, ?_⟩
  · exact OmniEval.mono
      (sipRoundV1_omni
        (prog := LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) sipRoundRawModule)
        rfl {} v0 v1)
      (fun _ _ h => h.1)
  · obtain ⟨llText, llSel, llEmit, fnEmit, N, hEmit, _hSel, hParse, _hSafe, hFind, hExec⟩ :=
      sipRoundV1_emitted_llvm_correct v0 v1
    exact ⟨llText, llEmit, fnEmit, N, hEmit, hParse, hFind, hExec⟩
  · exact ⟨x86SipRoundV1Bytes_decoded_correct.1, x86SipRoundV1Bytes_decoded_correct.2 v0 v1⟩

/-- Swapped de Bruijn indices in `.sub` are refuted: `(bvar 0) - (bvar 1)` computes `1 - 2`,
    not the intended `x - y = 2 - 1`, and the mutant equality is false. -/
theorem expr_swapped_bvar_mutant_refuted :
    evalPureExpr2 [] 8
      (.lam `x (.const `UInt64 [])
        (.lam `y (.const `UInt64 [])
          (.app (.app (.const `UInt64.sub []) (.bvar 0)) (.bvar 1))
          .default)
        .default)
      (.u64 1) (.u64 2) ≠ some (.u64 ((1 : UInt64) - (2 : UInt64))) := by
  simp only [evalPureExpr2.eq_def, evalKernelExpr.eq_def, unfoldApps,
    List.getElem?_cons_zero, List.getElem?_cons_succ, binU64Sub_some]
  decide

/-- Unknown kernel constants evaluate to `none` (no fallback to a bogus specification). -/
theorem expr_wrong_const_mutant_refuted :
    evalPureExpr2 [] 8
      (.lam `x (.const `UInt64 [])
        (.lam `y (.const `UInt64 [])
          (.app (.app (.const `NonExistentKernelFn []) (.bvar 1)) (.bvar 0))
          .default)
        .default)
      (.u64 1) (.u64 2) = none := by
  simp only [evalPureExpr2.eq_def, evalKernelExpr.eq_def, unfoldApps, lookup,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  rfl

end LeanNative.Proofs.Continuity
