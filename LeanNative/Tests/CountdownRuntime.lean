import LeanNative.Backend.CountdownRuntime
import LeanNative.Backend.LLVMAst.Parse
import LeanNative.IR.LNIR0

namespace LeanNative.Countdown.Runtime.Tests

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Runtime

private def captured : String := r#"target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
declare ptr @lean_native_rt_box(i64)
declare void @lean_native_rt_dec(ptr)
declare zeroext i8 @lean_native_rt_nat_dec_eq(ptr, ptr)
declare ptr @lean_native_rt_nat_sub(ptr, ptr)
declare i64 @lean_native_rt_uint64_of_nat(ptr)"#

private def parsed : LLVMModule := (parseModule captured).getD default

private def src : LNIR0.Module := { moduleName := "countdown", decls := [] }

private def box : LLVMExtern :=
  { name := "lean_native_rt_box", paramTys := [.int .i64], retTy := .ptr 0 }

private def decEq : LLVMExtern :=
  { name := "lean_native_rt_nat_dec_eq", paramTys := [.ptr 0, .ptr 0],
    retTy := .int .i8, retExtAttr := some .zeroext }

private def natSub : LLVMExtern :=
  { name := "lean_native_rt_nat_sub", paramTys := [.ptr 0, .ptr 0], retTy := .ptr 0 }

private def dec : LLVMExtern :=
  { name := "lean_native_rt_dec", paramTys := [.ptr 0], retTy := .void }

private def ofNat : LLVMExtern :=
  { name := "lean_native_rt_uint64_of_nat", paramTys := [.ptr 0], retTy := .int .i64 }

private def mapNamed (m : LLVMModule) (name : String) (g : LLVMExtern → LLVMExtern) : LLVMModule :=
  { m with externs := m.externs.map fun e => if e.name == name then g e else e }

private def i8t : LLVMType := .int .i8
private def i64t : LLVMType := .int .i64

#guard parsed.triple == "x86_64-unknown-linux-gnu"
#guard parsed.externs == [box, dec, decEq, natSub, ofNat]
#guard check src parsed

#guard parsed.externs.all fun e =>
  !check src { parsed with externs := parsed.externs.filter (·.name != e.name) } &&
  !check src { parsed with externs := parsed.externs ++ [e] }

#guard !check src (mapNamed parsed box.name fun e => { e with retTy := i64t })
#guard !check src (mapNamed parsed box.name fun e => { e with paramTys := [.int .i32] })
#guard !check src (mapNamed parsed box.name fun e => { e with paramExtAttrs := [some .signext] })
#guard !check src (mapNamed parsed decEq.name fun e => { e with retTy := .int .i32 })
#guard !check src (mapNamed parsed decEq.name fun e => { e with paramTys := [.ptr 0] })
#guard !check src (mapNamed parsed natSub.name fun e => { e with retTy := i64t })
#guard !check src (mapNamed parsed dec.name fun e => { e with retTy := i8t })
#guard !check src (mapNamed parsed ofNat.name fun e => { e with retTy := .ptr 0 })
#guard !check src (mapNamed parsed ofNat.name fun e => { e with paramTys := [i64t] })

#guard !check src (mapNamed parsed decEq.name fun e => { e with retExtAttr := none })
#guard !check src (mapNamed parsed decEq.name fun e => { e with retExtAttr := some .signext })
#guard !check src (mapNamed parsed box.name fun e => { e with retExtAttr := some .signext })
#guard !check src (mapNamed parsed dec.name fun e => { e with retExtAttr := some .zeroext })
#guard !check src (mapNamed parsed ofNat.name fun e => { e with retExtAttr := some .signext })
#guard !check src (mapNamed parsed natSub.name fun e => { e with retExtAttr := some .zeroext })

private def localDecl (name : String) : LNIR0.Decl :=
  { name := name, params := [], retTy := .unit, body := .unreachable }

#guard parsed.externs.all fun e =>
  !check { src with decls := [localDecl e.name] } parsed &&
  !check { src with constReads := [(e.name, "void", "x")] } parsed &&
  !check { src with externSigs := [(e.name, [.obj], .obj)] } parsed

-- Toolchain shims have no ordinary external signature, even if its types agree.
#guard !check { src with externSigs := [(box.name, [.scalar .i64], .obj)] } parsed
#guard !check { src with externSigs := [(decEq.name, [.obj, .obj], .scalar .i8)] } parsed
#guard !check { src with externSigs := [(natSub.name, [.obj, .obj], .obj)] } parsed
#guard !check { src with externSigs := [(dec.name, [.obj], .unit)] } parsed
#guard !check { src with externSigs := [(ofNat.name, [.obj], .scalar .i64)] } parsed

private def shadowFn : LLVMFn :=
  { name := box.name, retTy := .ptr 0, params := [{ name := "x", ty := i64t }],
    blocks := [{ label := "entry", term := .ret (some (.ptr 0, .constNull)) }] }

private def shadowGlobal : LLVMGlobal :=
  { name := dec.name, ty := .ptr 0 }

#guard !check src { parsed with fns := shadowFn :: parsed.fns }
#guard !check src { parsed with globals := [shadowGlobal] }
#guard !check src { parsed with fns := { shadowFn with name := ofNat.name } :: parsed.fns }
#guard !check src { parsed with globals := [{ shadowGlobal with name := natSub.name }] }

#guard check { src with decls := [localDecl "l_other"] } parsed
#guard check { src with externSigs := [("lean_inc", [.obj], .unit)] } parsed
#guard check { src with constReads := [("__lnir_const_l_x", "lean_object*", "l_x")] } parsed
#guard check src { parsed with externs :=
  { name := "lean_inc", retTy := .void, paramTys := [.ptr 0] } :: parsed.externs }
#guard check src { parsed with fns :=
  { shadowFn with name := "l_other" } :: parsed.fns }
#guard check src { parsed with globals := [{ shadowGlobal with name := "k" }] }

end LeanNative.Countdown.Runtime.Tests
