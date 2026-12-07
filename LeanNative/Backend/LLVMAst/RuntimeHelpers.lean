import LeanNative.IR.Types
import LeanNative.Backend.LLVMAst.Emit

/-!
# Self-Contained `weak_odr` Runtime & C-ABI Benchmark Helpers (`LeanNative.Backend.LLVMAst.RuntimeHelpers`)

Holds the `weak_odr` LLVM 18 runtime helper and C-ABI benchmark kernel definitions
emitted into hosted modules by `LeanNative.Backend.LLVM.emitRuntimeAndCAbiHelpers`.
Import discipline: depends ONLY on `LeanNative.IR.Types` and `LLVMAst.Emit`
(never imports `LeanNative.Semantics`).
-/

namespace LeanNative.Backend.LLVMAst.Emit

open LeanNative.IR

def emitRuntimeAndCAbiHelpersImpl
    (decRefColdDecl incRefHugeNDecl : String)
    (hostedLiteralExternDecls : List String)
    (hostedAllocExternDeclsFor : TargetArch → List String)
    (incFnLines decFnLines decObjFnLines : String → Bool → List String)
    (ctorTagFnLines allocRawFnLines : String → List String)
    (freeObjFnLines : String → Bool → List String)
    (allocCtorFnLinesFor : String → TargetArch → List String)
    (optimized : Bool) (target : TargetArch := .x86_64) : String :=
  let sarrayDataByteOffset (t : TargetArch) : Nat := if t.isILP32 then 16 else 24
  let attr := if optimized then "#0" else "#1"
  let loopMd := if optimized then ", !llvm.loop !0" else ", !llvm.loop !3"
  let clmulDecl :=
    if target.isAArch64 then
      "declare <16 x i8> @llvm.aarch64.neon.pmull64(i64, i64) #2\ndeclare <2 x i64> @llvm.aarch64.crypto.eor3u.v2i64(<2 x i64>, <2 x i64>, <2 x i64>) #2\ndeclare i64 @llvm.vscale.i64() #2"
    else if target == .x86_64 || target == .hybridCpuGpu then
      "declare <2 x i64> @llvm.x86.pclmulqdq(<2 x i64>, <2 x i64>, i8 immarg) #2"
    else ""
  -- Both formats share the block grid, reference averaging, and reductions.
  -- Decode before averaging: UInt16 values above 1023 wrap exactly like ByteArray extraction.
  let mkLumaAcceptance16x16Fn (u16 : Bool) : String :=
    let suffix := if u16 then "u16le" else "u8"
    let elem := if u16 then "i16" else "i8"
    let splat (n : Nat) := "<" ++ String.intercalate ", " (List.replicate 16 s!"i32 {n}") ++ ">"
    let widen (name raw : String) :=
      if u16 then
        s!"%{name}raw = zext <16 x i16> %{raw} to <16 x i32>\n  %{name}shift = lshr <16 x i32> %{name}raw, {splat 2}\n  %{name} = and <16 x i32> %{name}shift, {splat 255}"
      else s!"%{name} = zext <16 x i8> %{raw} to <16 x i32>"
    let scalar (name : String) :=
      if u16 then
        s!"  %{name}wide = zext i16 %{name}raw to i32\n  %{name}shift = lshr i32 %{name}wide, 2\n  %{name} = and i32 %{name}shift, 255"
      else s!"  %{name} = zext i8 %{name}raw to i32"
    let thirdLane (x : Nat) :=
      let prev := if x == 0 then "poison" else s!"%third{x - 1}"
      s!"  %tx{x} = add i64 %bxi, {x}\n  %txs{x} = mul i64 %tx{x}, 3\n  %tb{x} = add i64 %tr, %txs{x}\n  %t{x}_0row = mul i64 %srcW, 0\n  %t{x}_0off = add i64 %t{x}_0row, 0\n  %t{x}_0idx = add i64 %tb{x}, %t{x}_0off\n  %t{x}_0ptr = getelementptr {elem}, ptr %src, i64 %t{x}_0idx\n  %t{x}_0raw = load {elem}, ptr %t{x}_0ptr, align 1\n{scalar s!"t{x}_0"}\n  %t{x}_1row = mul i64 %srcW, 0\n  %t{x}_1off = add i64 %t{x}_1row, 1\n  %t{x}_1idx = add i64 %tb{x}, %t{x}_1off\n  %t{x}_1ptr = getelementptr {elem}, ptr %src, i64 %t{x}_1idx\n  %t{x}_1raw = load {elem}, ptr %t{x}_1ptr, align 1\n{scalar s!"t{x}_1"}\n  %t{x}_2row = mul i64 %srcW, 0\n  %t{x}_2off = add i64 %t{x}_2row, 2\n  %t{x}_2idx = add i64 %tb{x}, %t{x}_2off\n  %t{x}_2ptr = getelementptr {elem}, ptr %src, i64 %t{x}_2idx\n  %t{x}_2raw = load {elem}, ptr %t{x}_2ptr, align 1\n{scalar s!"t{x}_2"}\n  %t{x}_3row = mul i64 %srcW, 1\n  %t{x}_3off = add i64 %t{x}_3row, 0\n  %t{x}_3idx = add i64 %tb{x}, %t{x}_3off\n  %t{x}_3ptr = getelementptr {elem}, ptr %src, i64 %t{x}_3idx\n  %t{x}_3raw = load {elem}, ptr %t{x}_3ptr, align 1\n{scalar s!"t{x}_3"}\n  %t{x}_4row = mul i64 %srcW, 1\n  %t{x}_4off = add i64 %t{x}_4row, 1\n  %t{x}_4idx = add i64 %tb{x}, %t{x}_4off\n  %t{x}_4ptr = getelementptr {elem}, ptr %src, i64 %t{x}_4idx\n  %t{x}_4raw = load {elem}, ptr %t{x}_4ptr, align 1\n{scalar s!"t{x}_4"}\n  %t{x}_5row = mul i64 %srcW, 1\n  %t{x}_5off = add i64 %t{x}_5row, 2\n  %t{x}_5idx = add i64 %tb{x}, %t{x}_5off\n  %t{x}_5ptr = getelementptr {elem}, ptr %src, i64 %t{x}_5idx\n  %t{x}_5raw = load {elem}, ptr %t{x}_5ptr, align 1\n{scalar s!"t{x}_5"}\n  %t{x}_6row = mul i64 %srcW, 2\n  %t{x}_6off = add i64 %t{x}_6row, 0\n  %t{x}_6idx = add i64 %tb{x}, %t{x}_6off\n  %t{x}_6ptr = getelementptr {elem}, ptr %src, i64 %t{x}_6idx\n  %t{x}_6raw = load {elem}, ptr %t{x}_6ptr, align 1\n{scalar s!"t{x}_6"}\n  %t{x}_7row = mul i64 %srcW, 2\n  %t{x}_7off = add i64 %t{x}_7row, 1\n  %t{x}_7idx = add i64 %tb{x}, %t{x}_7off\n  %t{x}_7ptr = getelementptr {elem}, ptr %src, i64 %t{x}_7idx\n  %t{x}_7raw = load {elem}, ptr %t{x}_7ptr, align 1\n{scalar s!"t{x}_7"}\n  %t{x}_8row = mul i64 %srcW, 2\n  %t{x}_8off = add i64 %t{x}_8row, 2\n  %t{x}_8idx = add i64 %tb{x}, %t{x}_8off\n  %t{x}_8ptr = getelementptr {elem}, ptr %src, i64 %t{x}_8idx\n  %t{x}_8raw = load {elem}, ptr %t{x}_8ptr, align 1\n{scalar s!"t{x}_8"}\n  %ts{x}_1 = add i32 %t{x}_0, %t{x}_1\n  %ts{x}_2 = add i32 %ts{x}_1, %t{x}_2\n  %ts{x}_3 = add i32 %ts{x}_2, %t{x}_3\n  %ts{x}_4 = add i32 %ts{x}_3, %t{x}_4\n  %ts{x}_5 = add i32 %ts{x}_4, %t{x}_5\n  %ts{x}_6 = add i32 %ts{x}_5, %t{x}_6\n  %ts{x}_7 = add i32 %ts{x}_6, %t{x}_7\n  %ts{x}_8 = add i32 %ts{x}_7, %t{x}_8\n  %ta{x} = add i32 %ts{x}_8, 4\n  %tm{x} = mul i32 %ta{x}, 7282\n  %tv{x} = lshr i32 %tm{x}, 16\n  %third{x} = insertelement <16 x i32> {prev}, i32 %tv{x}, i64 {x}"
    let q8Lane (x : Nat) :=
      let prev := if x == 0 then "poison" else s!"%q8v{x - 1}"
      s!"  %qdx{x} = add i64 %bxi, {x}\n  %qx{x}prod = mul i64 %qdx{x}, %srcW\n  %qx{x}num = shl i64 %qx{x}prod, 8\n  %qx{x}q = udiv i64 %qx{x}num, %dstW\n  %qx{x}raw0 = lshr i64 %qx{x}q, 8\n  %qx{x}last = sub i64 %srcW, 1\n  %qx{x}in = icmp ult i64 %qx{x}raw0, %srcW\n  %qx{x}0 = select i1 %qx{x}in, i64 %qx{x}raw0, i64 %qx{x}last\n  %qx{x}next = add i64 %qx{x}0, 1\n  %qx{x}more = icmp ult i64 %qx{x}next, %srcW\n  %qx{x}1 = select i1 %qx{x}more, i64 %qx{x}next, i64 %qx{x}0\n  %qx{x}frac64 = and i64 %qx{x}q, 255\n  %qx{x}f = trunc i64 %qx{x}frac64 to i32\n  %qx{x}inv = sub i32 256, %qx{x}f\n  %qp{x}_00idx = add i64 %qr0, %qx{x}0\n  %qp{x}_00ptr = getelementptr {elem}, ptr %src, i64 %qp{x}_00idx\n  %qp{x}_00raw = load {elem}, ptr %qp{x}_00ptr, align 1\n{scalar s!"qp{x}_00"}\n  %qp{x}_00w = mul i32 %qp{x}_00, %qx{x}inv\n  %qp{x}_01idx = add i64 %qr0, %qx{x}1\n  %qp{x}_01ptr = getelementptr {elem}, ptr %src, i64 %qp{x}_01idx\n  %qp{x}_01raw = load {elem}, ptr %qp{x}_01ptr, align 1\n{scalar s!"qp{x}_01"}\n  %qp{x}_01w = mul i32 %qp{x}_01, %qx{x}f\n  %qp{x}_10idx = add i64 %qr1, %qx{x}0\n  %qp{x}_10ptr = getelementptr {elem}, ptr %src, i64 %qp{x}_10idx\n  %qp{x}_10raw = load {elem}, ptr %qp{x}_10ptr, align 1\n{scalar s!"qp{x}_10"}\n  %qp{x}_10w = mul i32 %qp{x}_10, %qx{x}inv\n  %qp{x}_11idx = add i64 %qr1, %qx{x}1\n  %qp{x}_11ptr = getelementptr {elem}, ptr %src, i64 %qp{x}_11idx\n  %qp{x}_11raw = load {elem}, ptr %qp{x}_11ptr, align 1\n{scalar s!"qp{x}_11"}\n  %qp{x}_11w = mul i32 %qp{x}_11, %qx{x}f\n  %qt{x} = add i32 %qp{x}_00w, %qp{x}_01w\n  %qb{x} = add i32 %qp{x}_10w, %qp{x}_11w\n  %qtw{x} = mul i32 %qt{x}, %qyinv\n  %qbw{x} = mul i32 %qb{x}, %qyf\n  %qs{x} = add i32 %qtw{x}, %qbw{x}\n  %qa{x} = add i32 %qs{x}, 32768\n  %qv{x} = lshr i32 %qa{x}, 16\n  %q8v{x} = insertelement <16 x i32> {prev}, i32 %qv{x}, i64 {x}"
    let extra := String.intercalate "\n" (
      ["choose2:\n  br i1 %two, label %half, label %choose3\nchoose3:\n  br i1 %three, label %third, label %q8\nthird:\n  %ty = mul i64 %dy, 3\n  %tr = mul i64 %ty, %srcW"] ++
      (List.range 16).map thirdLane ++
      ["  br label %reduce\nq8:\n  %qyprod = mul i64 %dy, %srcH\n  %qynum = shl i64 %qyprod, 8\n  %qyq = udiv i64 %qynum, %dstH\n  %qyraw0 = lshr i64 %qyq, 8\n  %qylast = sub i64 %srcH, 1\n  %qyin = icmp ult i64 %qyraw0, %srcH\n  %qy0 = select i1 %qyin, i64 %qyraw0, i64 %qylast\n  %qynext = add i64 %qy0, 1\n  %qymore = icmp ult i64 %qynext, %srcH\n  %qy1 = select i1 %qymore, i64 %qynext, i64 %qy0\n  %qyfrac64 = and i64 %qyq, 255\n  %qyf = trunc i64 %qyfrac64 to i32\n  %qyinv = sub i32 256, %qyf\n  %qr0 = mul i64 %qy0, %srcW\n  %qr1 = mul i64 %qy1, %srcW"] ++
      (List.range 16).map q8Lane ++ ["  br label %reduce"])
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_luma_acceptance_16x16_{suffix}(ptr noalias noundef readonly %src, i64 noundef %srcW, i64 noundef %srcH, ptr noalias noundef readonly %dst, i64 noundef %dstW, i64 noundef %dstH, ptr noalias noundef writeonly %outMetrics4) {attr} \{",
      "entry:\n  store i64 0, ptr %outMetrics4, align 8\n  %o1 = getelementptr i64, ptr %outMetrics4, i64 1\n  %o2 = getelementptr i64, ptr %outMetrics4, i64 2\n  %o3 = getelementptr i64, ptr %outMetrics4, i64 3\n  store i64 0, ptr %o1, align 8\n  store i64 0, ptr %o2, align 8\n  store i64 1, ptr %o3, align 8\n  %wok = icmp uge i64 %dstW, 16\n  %hok = icmp uge i64 %dstH, 16\n  %ok = and i1 %wok, %hok\n  %oneW = icmp eq i64 %srcW, %dstW\n  %oneH = icmp eq i64 %srcH, %dstH\n  %one = and i1 %oneW, %oneH\n  %twoWsize = mul i64 %dstW, 2\n  %twoW = icmp eq i64 %srcW, %twoWsize\n  %twoHsize = mul i64 %dstH, 2\n  %twoH = icmp eq i64 %srcH, %twoHsize\n  %two = and i1 %twoW, %twoH\n  %threeWsize = mul i64 %dstW, 3\n  %threeW = icmp eq i64 %srcW, %threeWsize\n  %threeHsize = mul i64 %dstH, 3\n  %threeH = icmp eq i64 %srcH, %threeHsize\n  %three = and i1 %threeW, %threeH\n  %wide = icmp uge i64 %dstW, 256\n  %tall = icmp uge i64 %dstH, 256\n  %sx = select i1 %wide, i64 64, i64 16\n  %sy = select i1 %tall, i64 64, i64 16\n  %xlim = sub i64 %dstW, 16\n  %ylim = sub i64 %dstH, 16\n  br i1 %ok, label %by, label %exit",
      "by:\n  %byi = phi i64 [ 0, %entry ], [ %byn, %nexty ]\n  %oldmaxy = phi i64 [ 0, %entry ], [ %newmax, %nexty ]\n  %oldsqy = phi i64 [ 0, %entry ], [ %newsq, %nexty ]\n  %oldpixy = phi i64 [ 0, %entry ], [ %newpix, %nexty ]\n  %oldoky = phi i64 [ 1, %entry ], [ %newok, %nexty ]\n  br label %bx",
      "bx:\n  %bxi = phi i64 [ 0, %by ], [ %bxn, %blockend ]\n  %oldmax = phi i64 [ %oldmaxy, %by ], [ %newmax, %blockend ]\n  %oldsq = phi i64 [ %oldsqy, %by ], [ %newsq, %blockend ]\n  %oldpix = phi i64 [ %oldpixy, %by ], [ %newpix, %blockend ]\n  %oldok = phi i64 [ %oldoky, %by ], [ %newok, %blockend ]\n  br label %row",
      s!"row:\n  %y = phi i64 [ 0, %bx ], [ %yn, %reduce ]\n  %sad = phi i32 [ 0, %bx ], [ %sadn, %reduce ]\n  %black = phi i32 [ 0, %bx ], [ %blackn, %reduce ]\n  %refsum = phi i32 [ 0, %bx ], [ %refn, %reduce ]\n  %sse = phi i32 [ 0, %bx ], [ %ssen, %reduce ]\n  %dy = add i64 %byi, %y\n  %dr = mul i64 %dy, %dstW\n  %di = add i64 %dr, %bxi\n  %dp = getelementptr {elem}, ptr %dst, i64 %di\n  %db = load <16 x {elem}>, ptr %dp, align 1\n  {widen "d" "db"}\n  br i1 %one, label %same, label %choose2",
      s!"same:\n  %sp = getelementptr {elem}, ptr %src, i64 %di\n  %sb = load <16 x {elem}>, ptr %sp, align 1\n  {widen "r1" "sb"}\n  br label %reduce",
      s!"half:\n  %sr = mul i64 %dy, %srcW\n  %si0 = add i64 %sr, %bxi\n  %si = shl i64 %si0, 1\n  %si1 = add i64 %si, %srcW\n  %p0 = getelementptr {elem}, ptr %src, i64 %si\n  %p1 = getelementptr {elem}, ptr %src, i64 %si1\n  %a = load <32 x {elem}>, ptr %p0, align 1\n  %b = load <32 x {elem}>, ptr %p1, align 1\n  %ae8 = shufflevector <32 x {elem}> %a, <32 x {elem}> poison, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>\n  {widen "ae" "ae8"}\n  %ao8 = shufflevector <32 x {elem}> %a, <32 x {elem}> poison, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>\n  {widen "ao" "ao8"}\n  %be8 = shufflevector <32 x {elem}> %b, <32 x {elem}> poison, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>\n  {widen "be" "be8"}\n  %bo8 = shufflevector <32 x {elem}> %b, <32 x {elem}> poison, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>\n  {widen "bo" "bo8"}\n  %ab = add <16 x i32> %ae, %ao\n  %bb = add <16 x i32> %be, %bo\n  %sum = add <16 x i32> %ab, %bb\n  %rounded = add <16 x i32> %sum, <i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2>\n  %r2 = lshr <16 x i32> %rounded, <i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2>\n  br label %reduce",
      extra,
      "reduce:\n  %r = phi <16 x i32> [ %r1, %same ], [ %r2, %half ], [ %third15, %third ], [ %q8v15, %q8 ]\n  %dge = icmp uge <16 x i32> %d, %r\n  %drd = sub <16 x i32> %d, %r\n  %rdd = sub <16 x i32> %r, %d\n  %ad = select <16 x i1> %dge, <16 x i32> %drd, <16 x i32> %rdd\n  %rge = icmp uge <16 x i32> %r, <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>\n  %r16 = sub <16 x i32> %r, <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>\n  %b16 = sub <16 x i32> <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>, %r\n  %bd = select <16 x i1> %rge, <16 x i32> %r16, <16 x i32> %b16\n  %sq = mul <16 x i32> %ad, %ad\n  %rsad = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %ad)\n  %rblack = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %bd)\n  %rref = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %r)\n  %rsse = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %sq)\n  %sadn = add i32 %sad, %rsad\n  %blackn = add i32 %black, %rblack\n  %refn = add i32 %refsum, %rref\n  %ssen = add i32 %sse, %rsse\n  %yn = add i64 %y, 1\n  %rowdone = icmp eq i64 %yn, 16\n  br i1 %rowdone, label %blockend, label %row",
      "blockend:\n  %sad64 = zext i32 %sadn to i64\n  %sq64 = zext i32 %ssen to i64\n  %larger = icmp ugt i64 %sad64, %oldmax\n  %newmax = select i1 %larger, i64 %sad64, i64 %oldmax\n  store i64 %newmax, ptr %outMetrics4, align 8\n  %newsq = add i64 %oldsq, %sq64\n  store i64 %newsq, ptr %o1, align 8\n  %newpix = add i64 %oldpix, 256\n  store i64 %newpix, ptr %o2, align 8\n  %bright = icmp uge i32 %refn, 6144\n  %worse = icmp uge i32 %sadn, %blackn\n  %bad = and i1 %bright, %worse\n  %newok = select i1 %bad, i64 0, i64 %oldok\n  store i64 %newok, ptr %o3, align 8\n  %bxn = add i64 %bxi, %sx\n  %morex = icmp ule i64 %bxn, %xlim\n  br i1 %morex, label %bx, label %nexty",
      "nexty:\n  %byn = add i64 %byi, %sy\n  %morey = icmp ule i64 %byn, %ylim\n  br i1 %morey, label %by, label %exit",
      "exit:\n  ret void\n}"
    ]
  -- Q8 weights sum to 65536. Even 65535 * 65536 + 32768 fits unsigned i32.
  -- Keep the logical shift before the 10-bit clamp; signed arithmetic corrupts U16.
  let mkQ8Body (u16 : Bool) : String :=
    let body := String.intercalate "\n" [
      "check.tab:\n  br i1 %use_tab, label %init.xtab, label %row",
      "init.xtab:\n  %tx = phi i64 [ 0, %check.tab ], [ %tx_next, %init.xtab ]\n  %tnx = mul i64 %tx, %scaleX\n  %tqx = udiv i64 %tnx, %dstW\n  %trawX = lshr i64 %tqx, 8\n  %txIn = icmp ult i64 %trawX, %srcW\n  %tsx0 = select i1 %txIn, i64 %trawX, i64 %lastX\n  %txPlus = add i64 %tsx0, 1\n  %txNextIn = icmp ult i64 %txPlus, %srcW\n  %tsx1 = select i1 %txNextIn, i64 %txPlus, i64 %tsx0\n  %tfx64 = and i64 %tqx, 255\n  %tfx = trunc i64 %tfx64 to i32\n  %tsx0p = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %tx\n  store i64 %tsx0, ptr %tsx0p, align 8\n  %tsx1p = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %tx\n  store i64 %tsx1, ptr %tsx1p, align 8\n  %tfxp = getelementptr inbounds [4096 x i32], ptr %fx_tab, i64 0, i64 %tx\n  store i32 %tfx, ptr %tfxp, align 4\n  %tx_next = add nuw i64 %tx, 1\n  %tdone = icmp eq i64 %tx_next, %dstW\n  br i1 %tdone, label %row, label %init.xtab",
      "row:\n  %dy = phi i64 [ 0, %check.tab ], [ 0, %init.xtab ], [ %nextY, %rowEnd ]\n  %ny = mul i64 %dy, %scaleY\n  %qy = udiv i64 %ny, %dstH\n  %rawY = lshr i64 %qy, 8\n  %yIn = icmp ult i64 %rawY, %srcH\n  %sy0 = select i1 %yIn, i64 %rawY, i64 %lastY\n  %yPlus = add i64 %sy0, 1\n  %yNextIn = icmp ult i64 %yPlus, %srcH\n  %sy1 = select i1 %yNextIn, i64 %yPlus, i64 %sy0\n  %fy64 = and i64 %qy, 255\n  %fy = trunc i64 %fy64 to i32\n  %ify = sub i32 256, %fy\n  %r0 = mul i64 %sy0, %srcStride\n  %r1 = mul i64 %sy1, %srcStride\n  %dr = mul i64 %dy, %dstW\n  %fy_seed = insertelement <4 x i32> poison, i32 %fy, i64 0\n  %fy4 = shufflevector <4 x i32> %fy_seed, <4 x i32> poison, <4 x i32> zeroinitializer\n  %ify_seed = insertelement <4 x i32> poison, i32 %ify, i64 0\n  %ify4 = shufflevector <4 x i32> %ify_seed, <4 x i32> poison, <4 x i32> zeroinitializer\n  br i1 %use_tab, label %vec.check, label %col",
      "vec.check:\n  %dx4 = phi i64 [ 0, %row ], [ %next4, %vec.body ]\n  %next4 = add nuw i64 %dx4, 4\n  %fits4 = icmp ule i64 %next4, %dstW\n  br i1 %fits4, label %vec.body, label %tail.check",
      "vec.body:\n  %fxp4 = getelementptr inbounds [4096 x i32], ptr %fx_tab, i64 0, i64 %dx4\n  %fx4 = load <4 x i32>, ptr %fxp4, align 16\n  %ifx4 = sub <4 x i32> <i32 256, i32 256, i32 256, i32 256>, %fx4\n  %vx0 = add i64 %dx4, 0\n  %vsx0p0 = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %vx0\n  %vsx0_0 = load i64, ptr %vsx0p0, align 8\n  %vsx1p0 = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %vx0\n  %vsx1_0 = load i64, ptr %vsx1p0, align 8\n  %vi00_0 = add i64 %r0, %vsx0_0\n  %va00_0 = getelementptr i8, ptr %src, i64 %vi00_0\n  %vb00_0 = load i8, ptr %va00_0, align 1\n  %vp00_0 = zext i8 %vb00_0 to i32\n  %v00_0 = insertelement <4 x i32> poison, i32 %vp00_0, i64 0\n  %vi01_0 = add i64 %r0, %vsx1_0\n  %va01_0 = getelementptr i8, ptr %src, i64 %vi01_0\n  %vb01_0 = load i8, ptr %va01_0, align 1\n  %vp01_0 = zext i8 %vb01_0 to i32\n  %v01_0 = insertelement <4 x i32> poison, i32 %vp01_0, i64 0\n  %vi10_0 = add i64 %r1, %vsx0_0\n  %va10_0 = getelementptr i8, ptr %src, i64 %vi10_0\n  %vb10_0 = load i8, ptr %va10_0, align 1\n  %vp10_0 = zext i8 %vb10_0 to i32\n  %v10_0 = insertelement <4 x i32> poison, i32 %vp10_0, i64 0\n  %vi11_0 = add i64 %r1, %vsx1_0\n  %va11_0 = getelementptr i8, ptr %src, i64 %vi11_0\n  %vb11_0 = load i8, ptr %va11_0, align 1\n  %vp11_0 = zext i8 %vb11_0 to i32\n  %v11_0 = insertelement <4 x i32> poison, i32 %vp11_0, i64 0\n  %vx1 = add i64 %dx4, 1\n  %vsx0p1 = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %vx1\n  %vsx0_1 = load i64, ptr %vsx0p1, align 8\n  %vsx1p1 = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %vx1\n  %vsx1_1 = load i64, ptr %vsx1p1, align 8\n  %vi00_1 = add i64 %r0, %vsx0_1\n  %va00_1 = getelementptr i8, ptr %src, i64 %vi00_1\n  %vb00_1 = load i8, ptr %va00_1, align 1\n  %vp00_1 = zext i8 %vb00_1 to i32\n  %v00_1 = insertelement <4 x i32> %v00_0, i32 %vp00_1, i64 1\n  %vi01_1 = add i64 %r0, %vsx1_1\n  %va01_1 = getelementptr i8, ptr %src, i64 %vi01_1\n  %vb01_1 = load i8, ptr %va01_1, align 1\n  %vp01_1 = zext i8 %vb01_1 to i32\n  %v01_1 = insertelement <4 x i32> %v01_0, i32 %vp01_1, i64 1\n  %vi10_1 = add i64 %r1, %vsx0_1\n  %va10_1 = getelementptr i8, ptr %src, i64 %vi10_1\n  %vb10_1 = load i8, ptr %va10_1, align 1\n  %vp10_1 = zext i8 %vb10_1 to i32\n  %v10_1 = insertelement <4 x i32> %v10_0, i32 %vp10_1, i64 1\n  %vi11_1 = add i64 %r1, %vsx1_1\n  %va11_1 = getelementptr i8, ptr %src, i64 %vi11_1\n  %vb11_1 = load i8, ptr %va11_1, align 1\n  %vp11_1 = zext i8 %vb11_1 to i32\n  %v11_1 = insertelement <4 x i32> %v11_0, i32 %vp11_1, i64 1\n  %vx2 = add i64 %dx4, 2\n  %vsx0p2 = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %vx2\n  %vsx0_2 = load i64, ptr %vsx0p2, align 8\n  %vsx1p2 = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %vx2\n  %vsx1_2 = load i64, ptr %vsx1p2, align 8\n  %vi00_2 = add i64 %r0, %vsx0_2\n  %va00_2 = getelementptr i8, ptr %src, i64 %vi00_2\n  %vb00_2 = load i8, ptr %va00_2, align 1\n  %vp00_2 = zext i8 %vb00_2 to i32\n  %v00_2 = insertelement <4 x i32> %v00_1, i32 %vp00_2, i64 2\n  %vi01_2 = add i64 %r0, %vsx1_2\n  %va01_2 = getelementptr i8, ptr %src, i64 %vi01_2\n  %vb01_2 = load i8, ptr %va01_2, align 1\n  %vp01_2 = zext i8 %vb01_2 to i32\n  %v01_2 = insertelement <4 x i32> %v01_1, i32 %vp01_2, i64 2\n  %vi10_2 = add i64 %r1, %vsx0_2\n  %va10_2 = getelementptr i8, ptr %src, i64 %vi10_2\n  %vb10_2 = load i8, ptr %va10_2, align 1\n  %vp10_2 = zext i8 %vb10_2 to i32\n  %v10_2 = insertelement <4 x i32> %v10_1, i32 %vp10_2, i64 2\n  %vi11_2 = add i64 %r1, %vsx1_2\n  %va11_2 = getelementptr i8, ptr %src, i64 %vi11_2\n  %vb11_2 = load i8, ptr %va11_2, align 1\n  %vp11_2 = zext i8 %vb11_2 to i32\n  %v11_2 = insertelement <4 x i32> %v11_1, i32 %vp11_2, i64 2\n  %vx3 = add i64 %dx4, 3\n  %vsx0p3 = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %vx3\n  %vsx0_3 = load i64, ptr %vsx0p3, align 8\n  %vsx1p3 = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %vx3\n  %vsx1_3 = load i64, ptr %vsx1p3, align 8\n  %vi00_3 = add i64 %r0, %vsx0_3\n  %va00_3 = getelementptr i8, ptr %src, i64 %vi00_3\n  %vb00_3 = load i8, ptr %va00_3, align 1\n  %vp00_3 = zext i8 %vb00_3 to i32\n  %v00_3 = insertelement <4 x i32> %v00_2, i32 %vp00_3, i64 3\n  %vi01_3 = add i64 %r0, %vsx1_3\n  %va01_3 = getelementptr i8, ptr %src, i64 %vi01_3\n  %vb01_3 = load i8, ptr %va01_3, align 1\n  %vp01_3 = zext i8 %vb01_3 to i32\n  %v01_3 = insertelement <4 x i32> %v01_2, i32 %vp01_3, i64 3\n  %vi10_3 = add i64 %r1, %vsx0_3\n  %va10_3 = getelementptr i8, ptr %src, i64 %vi10_3\n  %vb10_3 = load i8, ptr %va10_3, align 1\n  %vp10_3 = zext i8 %vb10_3 to i32\n  %v10_3 = insertelement <4 x i32> %v10_2, i32 %vp10_3, i64 3\n  %vi11_3 = add i64 %r1, %vsx1_3\n  %va11_3 = getelementptr i8, ptr %src, i64 %vi11_3\n  %vb11_3 = load i8, ptr %va11_3, align 1\n  %vp11_3 = zext i8 %vb11_3 to i32\n  %v11_3 = insertelement <4 x i32> %v11_2, i32 %vp11_3, i64 3\n  %w004 = mul <4 x i32> %ifx4, %v00_3\n  %w014 = mul <4 x i32> %fx4, %v01_3\n  %w104 = mul <4 x i32> %ifx4, %v10_3\n  %w114 = mul <4 x i32> %fx4, %v11_3\n  %top4 = add <4 x i32> %w004, %w014\n  %bot4 = add <4 x i32> %w104, %w114\n  %wt4 = mul <4 x i32> %ify4, %top4\n  %wb4 = mul <4 x i32> %fy4, %bot4\n  %sum4 = add <4 x i32> %wt4, %wb4\n  %rounded4 = add <4 x i32> %sum4, <i32 32768, i32 32768, i32 32768, i32 32768>\n  %res4 = lshr <4 x i32> %rounded4, <i32 16, i32 16, i32 16, i32 16>\n  %bytes4 = trunc <4 x i32> %res4 to <4 x i8>\n  %di4 = add i64 %dr, %dx4\n  %dp4 = getelementptr i8, ptr %dst, i64 %di4\n  store <4 x i8> %bytes4, ptr %dp4, align 1\n  br label %vec.check",
      "tail.check:\n  %has_tail = icmp ult i64 %dx4, %dstW\n  br i1 %has_tail, label %col, label %rowEnd",
      "col:\n  %dx = phi i64 [ 0, %row ], [ %dx4, %tail.check ], [ %nextX, %col.compute ]\n  br i1 %use_tab, label %col.from_tab, label %col.from_div",
      "col.from_tab:\n  %sx0p = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %dx\n  %sx0_t = load i64, ptr %sx0p, align 8\n  %sx1p = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %dx\n  %sx1_t = load i64, ptr %sx1p, align 8\n  %fxp = getelementptr inbounds [4096 x i32], ptr %fx_tab, i64 0, i64 %dx\n  %fx_t = load i32, ptr %fxp, align 4\n  br label %col.compute",
      "col.from_div:\n  %nx = mul i64 %dx, %scaleX\n  %qx_d = udiv i64 %nx, %dstW\n  %drawX = lshr i64 %qx_d, 8\n  %dxIn = icmp ult i64 %drawX, %srcW\n  %dsx0 = select i1 %dxIn, i64 %drawX, i64 %lastX\n  %dxPlus = add i64 %dsx0, 1\n  %dxNextIn = icmp ult i64 %dxPlus, %srcW\n  %dsx1 = select i1 %dxNextIn, i64 %dxPlus, i64 %dsx0\n  %dfx64 = and i64 %qx_d, 255\n  %dfx = trunc i64 %dfx64 to i32\n  br label %col.compute",
      "col.compute:\n  %sx0 = phi i64 [ %sx0_t, %col.from_tab ], [ %dsx0, %col.from_div ]\n  %sx1 = phi i64 [ %sx1_t, %col.from_tab ], [ %dsx1, %col.from_div ]\n  %fx = phi i32 [ %fx_t, %col.from_tab ], [ %dfx, %col.from_div ]\n  %ifx = sub i32 256, %fx\n  %i00 = add i64 %r0, %sx0\n  %a00 = getelementptr i8, ptr %src, i64 %i00\n  %b00 = load i8, ptr %a00, align 1\n  %p00 = zext i8 %b00 to i32\n  %w00 = mul i32 %p00, %ifx\n  %i01 = add i64 %r0, %sx1\n  %a01 = getelementptr i8, ptr %src, i64 %i01\n  %b01 = load i8, ptr %a01, align 1\n  %p01 = zext i8 %b01 to i32\n  %w01 = mul i32 %p01, %fx\n  %i10 = add i64 %r1, %sx0\n  %a10 = getelementptr i8, ptr %src, i64 %i10\n  %b10 = load i8, ptr %a10, align 1\n  %p10 = zext i8 %b10 to i32\n  %w10 = mul i32 %p10, %ifx\n  %i11 = add i64 %r1, %sx1\n  %a11 = getelementptr i8, ptr %src, i64 %i11\n  %b11 = load i8, ptr %a11, align 1\n  %p11 = zext i8 %b11 to i32\n  %w11 = mul i32 %p11, %fx\n  %top = add i32 %w00, %w01\n  %bot = add i32 %w10, %w11\n  %wt = mul i32 %top, %ify\n  %wb = mul i32 %bot, %fy\n  %sum = add i32 %wt, %wb\n  %rounded = add i32 %sum, 32768\n  %value = lshr i32 %rounded, 16\n  %byte = trunc i32 %value to i8\n  %di = add i64 %dr, %dx\n  %dp = getelementptr i8, ptr %dst, i64 %di\n  store i8 %byte, ptr %dp, align 1\n  %nextX = add i64 %dx, 1\n  %moreX = icmp ult i64 %nextX, %dstW\n  br i1 %moreX, label %col, label %rowEnd",
      "rowEnd:\n  %nextY = add i64 %dy, 1\n  %moreY = icmp ult i64 %nextY, %dstH\n  br i1 %moreY, label %row, label %exit"
    ]
    if !u16 then body else
      (body.replace "i8" "i16")
        |>.replace "%bytes4 = trunc <4 x i32> %res4 to <4 x i16>"
          "%clamped4 = call <4 x i32> @llvm.umin.v4i32(<4 x i32> %res4, <4 x i32> <i32 1023, i32 1023, i32 1023, i32 1023>)\n  %bytes4 = trunc <4 x i32> %clamped4 to <4 x i16>"
        |>.replace "%byte = trunc i32 %value to i16"
          "%over = icmp ugt i32 %value, 1023\n  %clamped = select i1 %over, i32 1023, i32 %value\n  %byte = trunc i32 %clamped to i16"
  let mkLumaStatsFn (u16 : Bool) : String :=
    -- Unsigned reduction is exact: 16 * (65535 >>> 2)^2 < 2^32.
    let suffix := if u16 then "u16le" else "u8"
    let elem := if u16 then "i16" else "i8"
    let vectorValue := if u16 then "%v16 = lshr <16 x i32> %vraw, <i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2>" else "%v16 = add <16 x i32> %vraw, zeroinitializer"
    let loadValue := if u16 then "%raw = zext i16 %b to i64\n  %v = lshr i64 %raw, 2" else "%v = zext i8 %b to i64"
    let sample0 := if u16 then "%sv0 = lshr i32 %sr0, 2" else "%sv0 = add i32 %sr0, 0"
    let sample1 := if u16 then "%sv1 = lshr i32 %sr1, 2" else "%sv1 = add i32 %sr1, 0"
    let sample2 := if u16 then "%sv2 = lshr i32 %sr2, 2" else "%sv2 = add i32 %sr2, 0"
    let sample3 := if u16 then "%sv3 = lshr i32 %sr3, 2" else "%sv3 = add i32 %sr3, 0"
    String.intercalate "\n" [
      s!"define weak_odr dso_local i64 @lean_native_luma_stats_{suffix}(ptr noalias noundef readonly %src, i64 noundef %nPixels, i64 noundef %step) {attr} \{",
      "entry:\n  %has_px = icmp ugt i64 %nPixels, 0\n  %step_pos = icmp ugt i64 %step, 0\n  %ok = and i1 %has_px, %step_pos\n  br i1 %ok, label %dispatch, label %exit.zero",
      "dispatch:\n  %contiguous = icmp eq i64 %step, 1\n  br i1 %contiguous, label %vec16.check, label %stride.check",
      "stride.check:\n  %strided = icmp eq i64 %step, 16\n  br i1 %strided, label %vec4.check, label %scalar.check",
      "vec16.check:\n  %vec16.idx = phi i64 [ 0, %dispatch ], [ %vec16.idx.next, %vec16.body ]\n  %vec16.sum = phi i64 [ 0, %dispatch ], [ %vec16.sum.next, %vec16.body ]\n  %vec16.sumSq = phi i64 [ 0, %dispatch ], [ %vec16.sumSq.next, %vec16.body ]\n  %vec16.cnt = phi i64 [ 0, %dispatch ], [ %vec16.cnt.next, %vec16.body ]\n  %vec16.remaining = sub i64 %nPixels, %vec16.idx\n  %vec16.enough = icmp uge i64 %vec16.remaining, 16\n  br i1 %vec16.enough, label %vec16.body, label %scalar.check",
      s!"vec16.body:\n  %vp = getelementptr {elem}, ptr %src, i64 %vec16.idx\n  %vb = load <16 x {elem}>, ptr %vp, align 1\n  %vraw = zext <16 x {elem}> %vb to <16 x i32>\n  {vectorValue}\n  %vec16.sq = mul nuw <16 x i32> %v16, %v16\n  %vec16.sum.r = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %v16)\n  %vec16.sum.wide = zext i32 %vec16.sum.r to i64\n  %vec16.sum.next = add i64 %vec16.sum, %vec16.sum.wide\n  %vec16.sumSq.r = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %vec16.sq)\n  %vec16.sumSq.wide = zext i32 %vec16.sumSq.r to i64\n  %vec16.sumSq.next = add i64 %vec16.sumSq, %vec16.sumSq.wide\n  %vec16.cnt.next = add nuw i64 %vec16.cnt, 16\n  %vec16.idx.next = add nuw i64 %vec16.idx, 16\n  br label %vec16.check",
      "vec4.check:\n  %vec4.idx = phi i64 [ 0, %stride.check ], [ %vec4.idx.next, %vec4.body ]\n  %vec4.sum = phi i64 [ 0, %stride.check ], [ %vec4.sum.next, %vec4.body ]\n  %vec4.sumSq = phi i64 [ 0, %stride.check ], [ %vec4.sumSq.next, %vec4.body ]\n  %vec4.cnt = phi i64 [ 0, %stride.check ], [ %vec4.cnt.next, %vec4.body ]\n  %vec4.remaining = sub i64 %nPixels, %vec4.idx\n  %vec4.enough = icmp uge i64 %vec4.remaining, 49\n  br i1 %vec4.enough, label %vec4.body, label %scalar.check",
      s!"vec4.body:\n  %si0 = add i64 %vec4.idx, 0\n  %sp0 = getelementptr {elem}, ptr %src, i64 %si0\n  %sb0 = load {elem}, ptr %sp0, align 1\n  %sr0 = zext {elem} %sb0 to i32\n  {sample0}\n  %pack0 = insertelement <4 x i32> poison, i32 %sv0, i32 0\n  %si1 = add i64 %vec4.idx, 16\n  %sp1 = getelementptr {elem}, ptr %src, i64 %si1\n  %sb1 = load {elem}, ptr %sp1, align 1\n  %sr1 = zext {elem} %sb1 to i32\n  {sample1}\n  %pack1 = insertelement <4 x i32> %pack0, i32 %sv1, i32 1\n  %si2 = add i64 %vec4.idx, 32\n  %sp2 = getelementptr {elem}, ptr %src, i64 %si2\n  %sb2 = load {elem}, ptr %sp2, align 1\n  %sr2 = zext {elem} %sb2 to i32\n  {sample2}\n  %pack2 = insertelement <4 x i32> %pack1, i32 %sv2, i32 2\n  %si3 = add i64 %vec4.idx, 48\n  %sp3 = getelementptr {elem}, ptr %src, i64 %si3\n  %sb3 = load {elem}, ptr %sp3, align 1\n  %sr3 = zext {elem} %sb3 to i32\n  {sample3}\n  %pack3 = insertelement <4 x i32> %pack2, i32 %sv3, i32 3\n  %vec4.sq = mul nuw <4 x i32> %pack3, %pack3\n  %vec4.sum.r = call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %pack3)\n  %vec4.sum.wide = zext i32 %vec4.sum.r to i64\n  %vec4.sum.next = add i64 %vec4.sum, %vec4.sum.wide\n  %vec4.sumSq.r = call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %vec4.sq)\n  %vec4.sumSq.wide = zext i32 %vec4.sumSq.r to i64\n  %vec4.sumSq.next = add i64 %vec4.sumSq, %vec4.sumSq.wide\n  %vec4.cnt.next = add nuw i64 %vec4.cnt, 4\n  %vec4.advance = add i64 %vec4.idx, 64\n  %vec4.more = icmp ugt i64 %vec4.remaining, 64\n  %vec4.idx.next = select i1 %vec4.more, i64 %vec4.advance, i64 %nPixels\n  br label %vec4.check",
      "scalar.check:\n  %initial.idx = phi i64 [ 0, %stride.check ], [ %vec16.idx, %vec16.check ], [ %vec4.idx, %vec4.check ]\n  %initial.sum = phi i64 [ 0, %stride.check ], [ %vec16.sum, %vec16.check ], [ %vec4.sum, %vec4.check ]\n  %initial.sumSq = phi i64 [ 0, %stride.check ], [ %vec16.sumSq, %vec16.check ], [ %vec4.sumSq, %vec4.check ]\n  %initial.cnt = phi i64 [ 0, %stride.check ], [ %vec16.cnt, %vec16.check ], [ %vec4.cnt, %vec4.check ]\n  %tail = icmp ult i64 %initial.idx, %nPixels\n  br i1 %tail, label %loop.body, label %compute.out",
      s!"loop.body:\n  %idx = phi i64 [ %initial.idx, %scalar.check ], [ %idx_next, %loop.body ]\n  %sum = phi i64 [ %initial.sum, %scalar.check ], [ %sum_next, %loop.body ]\n  %sumSq = phi i64 [ %initial.sumSq, %scalar.check ], [ %sumSq_next, %loop.body ]\n  %cnt = phi i64 [ %initial.cnt, %scalar.check ], [ %cnt_next, %loop.body ]\n  %p = getelementptr {elem}, ptr %src, i64 %idx\n  %b = load {elem}, ptr %p, align 1\n  {loadValue}\n  %v2 = mul nuw i64 %v, %v\n  %sum_next = add i64 %sum, %v\n  %sumSq_next = add i64 %sumSq, %v2\n  %cnt_next = add nuw i64 %cnt, 1\n  %idx_next = add i64 %idx, %step\n  %remaining = sub i64 %nPixels, %idx\n  %more = icmp ult i64 %step, %remaining\n  br i1 %more, label %loop.body, label %compute.out",
      "compute.out:\n  %final.sum = phi i64 [ %initial.sum, %scalar.check ], [ %sum_next, %loop.body ]\n  %final.sumSq = phi i64 [ %initial.sumSq, %scalar.check ], [ %sumSq_next, %loop.body ]\n  %final.cnt = phi i64 [ %initial.cnt, %scalar.check ], [ %cnt_next, %loop.body ]\n  %mean = udiv i64 %final.sum, %final.cnt\n  %meanSq = udiv i64 %final.sumSq, %final.cnt\n  %sq = mul nuw i64 %mean, %mean\n  %gt = icmp ugt i64 %meanSq, %sq\n  %diff = sub i64 %meanSq, %sq\n  %var = select i1 %gt, i64 %diff, i64 0\n  %var_hi = shl i64 %var, 32\n  %mean_lo = and i64 %mean, 4294967295\n  %packed = or i64 %var_hi, %mean_lo\n  ret i64 %packed",
      "exit.zero:\n  ret i64 0\n}"
    ]
  let mkEnsureExclFn (fnName : String) (copyPayload : Bool) (elemShift : Nat := 3) : String :=
    let hdrBytes := sarrayDataByteOffset target
    let copyBytes := if copyPayload then "%total_bytes" else s!"{hdrBytes}"
    let maxWasmElems : UInt64 := (4294967295 - 16) >>> elemShift.toUInt64
    let max64Elems : UInt64 := (((0 : UInt64) - 1) - 24) >>> elemShift.toUInt64
    let bytesLine :=
      if elemShift == 0 then "  %bytes_data = add i64 %sz, 0"
      else s!"  %bytes_data = shl i64 %sz, {elemShift}"
    let loadSzAndStoreCap :=
      if target.isILP32 then
        "  %sz_ptr = getelementptr inbounds i8, ptr %arr, i64 8\n" ++
        "  %sz32 = load i32, ptr %sz_ptr, align 4\n" ++
        "  %sz = zext i32 %sz32 to i64\n" ++
        s!"{bytesLine}\n  %total_bytes = add i64 %bytes_data, {hdrBytes}\n" ++
        s!"  %n_ovf = icmp ugt i64 %sz, {maxWasmElems}\n  %b_ovf = icmp ugt i64 %total_bytes, 4294967295\n  %m_ovf = or i1 %n_ovf, %b_ovf\n  br i1 %m_ovf, label %alloc_trap, label %alloc_ok\n" ++
        "alloc_trap:\n  call void @llvm.trap()\n  unreachable\nalloc_ok:\n" ++
        "  %alloc_sz32 = trunc i64 %total_bytes to i32\n" ++
        s!"  %new_arr = call noalias ptr @malloc(i32 %alloc_sz32)\n  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %new_arr, ptr align 4 %arr, i64 {copyBytes}, i1 false)\n" ++
        "  %cs_ptr = getelementptr inbounds i8, ptr %new_arr, i64 4\n  store i16 0, ptr %cs_ptr, align 2\n" ++
        "  %cap_ptr = getelementptr inbounds i8, ptr %new_arr, i64 12\n  store i32 %sz32, ptr %cap_ptr, align 4\n  store i32 1, ptr %new_arr, align 4"
      else
        "  %sz_ptr = getelementptr inbounds i8, ptr %arr, i64 8\n" ++
        "  %sz = load i64, ptr %sz_ptr, align 8\n" ++
        s!"{bytesLine}\n  %total_bytes = add i64 %bytes_data, {hdrBytes}\n" ++
        s!"  %m_ovf = icmp ugt i64 %sz, {max64Elems}\n  br i1 %m_ovf, label %alloc_trap, label %alloc_ok\n" ++
        "alloc_trap:\n  call void @llvm.trap()\n  unreachable\nalloc_ok:\n" ++
        s!"  %new_arr = call noalias ptr @lean_native_alloc_raw(i64 %total_bytes)\n  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %new_arr, ptr align 8 %arr, i64 {copyBytes}, i1 false)\n" ++
        "  %cs_ptr = getelementptr inbounds i8, ptr %new_arr, i64 4\n  store i16 0, ptr %cs_ptr, align 2\n" ++
        "  %cap_ptr = getelementptr inbounds i8, ptr %new_arr, i64 16\n  store i64 %sz, ptr %cap_ptr, align 8\n  store i32 1, ptr %new_arr, align 4"
    String.intercalate "\n" [
      s!"define weak_odr dso_local ptr @{fnName}(ptr %arr) {attr} \{",
      "entry:\n  %is_null = icmp eq ptr %arr, null\n  br i1 %is_null, label %ret_same, label %chk_rc",
      "chk_rc:\n  %rc = load i32, ptr %arr, align 4\n  %is_excl = icmp eq i32 %rc, 1\n  %exp = call i1 @llvm.expect.i1(i1 %is_excl, i1 true)\n  br i1 %exp, label %ret_same, label %clone",
      "ret_same:\n  ret ptr %arr",
      s!"clone:\n{loadSzAndStoreCap}",
      "  %gt1 = icmp sgt i32 %rc, 1\n  br i1 %gt1, label %dec_old, label %done_clone",
      "dec_old:\n  %rc_prev = atomicrmw sub ptr %arr, i32 1 acq_rel, align 4\n  br label %done_clone\ndone_clone:\n  ret ptr %new_arr\n}"
    ]
  let mkCpuLoopFnWithAttr (fnAttr fnLoopMd sig : String) (bodyLines : List String) : String :=
    String.intercalate "\n" ([
      s!"define weak_odr dso_local void @{sig} {fnAttr} \{",
      "entry:\n  %cmp0 = icmp eq i64 %n, 0\n  br i1 %cmp0, label %exit, label %loop",
      "loop:\n  %i = phi i64 [ 0, %entry ], [ %i_next, %loop ]"
    ] ++ bodyLines ++ [
      s!"  %i_next = add nuw nsw i64 %i, 1\n  %done = icmp eq i64 %i_next, %n\n  br i1 %done, label %exit, label %loop{fnLoopMd}",
      "exit:\n  ret void\n}"
    ])
  let mkCpuLoopFn (sig : String) (bodyLines : List String) : String :=
    mkCpuLoopFnWithAttr attr loopMd sig bodyLines
  let mkU256LimbOpFn (fnName intrOp : String) : String :=
    String.intercalate "\n" [
      s!"define weak_odr dso_local \{ i256, i1 } @{fnName}(i256 %a, i256 %b) {attr} \{",
      "entry:",
      "  %a0 = trunc i256 %a to i64\n  %b0 = trunc i256 %b to i64",
      "  %as1 = lshr i256 %a, 64\n  %a1 = trunc i256 %as1 to i64\n  %bs1 = lshr i256 %b, 64\n  %b1 = trunc i256 %bs1 to i64",
      "  %as2 = lshr i256 %a, 128\n  %a2 = trunc i256 %as2 to i64\n  %bs2 = lshr i256 %b, 128\n  %b2 = trunc i256 %bs2 to i64",
      "  %as3 = lshr i256 %a, 192\n  %a3 = trunc i256 %as3 to i64\n  %bs3 = lshr i256 %b, 192\n  %b3 = trunc i256 %bs3 to i64",
      s!"  %s0 = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %a0, i64 %b0)\n  %r0 = extractvalue \{ i64, i1 } %s0, 0\n  %c0 = extractvalue \{ i64, i1 } %s0, 1",
      s!"  %s1a = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %a1, i64 %b1)\n  %r1a = extractvalue \{ i64, i1 } %s1a, 0\n  %c1a = extractvalue \{ i64, i1 } %s1a, 1\n  %c0z = zext i1 %c0 to i64\n  %s1b = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %r1a, i64 %c0z)\n  %r1 = extractvalue \{ i64, i1 } %s1b, 0\n  %c1b = extractvalue \{ i64, i1 } %s1b, 1\n  %c1 = or i1 %c1a, %c1b",
      s!"  %s2a = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %a2, i64 %b2)\n  %r2a = extractvalue \{ i64, i1 } %s2a, 0\n  %c2a = extractvalue \{ i64, i1 } %s2a, 1\n  %c1z = zext i1 %c1 to i64\n  %s2b = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %r2a, i64 %c1z)\n  %r2 = extractvalue \{ i64, i1 } %s2b, 0\n  %c2b = extractvalue \{ i64, i1 } %s2b, 1\n  %c2 = or i1 %c2a, %c2b",
      s!"  %s3a = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %a3, i64 %b3)\n  %r3a = extractvalue \{ i64, i1 } %s3a, 0\n  %c3a = extractvalue \{ i64, i1 } %s3a, 1\n  %c2z = zext i1 %c2 to i64\n  %s3b = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %r3a, i64 %c2z)\n  %r3 = extractvalue \{ i64, i1 } %s3b, 0\n  %c3b = extractvalue \{ i64, i1 } %s3b, 1\n  %c3 = or i1 %c3a, %c3b",
      "  %w0 = zext i64 %r0 to i256\n  %w1 = zext i64 %r1 to i256\n  %w1s = shl i256 %w1, 64\n  %w2 = zext i64 %r2 to i256\n  %w2s = shl i256 %w2, 128\n  %w3 = zext i64 %r3 to i256\n  %w3s = shl i256 %w3, 192",
      "  %o01 = or i256 %w0, %w1s\n  %o23 = or i256 %w2s, %w3s\n  %res = or i256 %o01, %o23",
      "  %p0 = insertvalue { i256, i1 } poison, i256 %res, 0\n  %p1 = insertvalue { i256, i1 } %p0, i1 %c3, 1\n  ret { i256, i1 } %p1\n}"
    ]
  let saxpyBody := [
    "  %px = getelementptr inbounds i64, ptr %x, i64 %i\n  %py = getelementptr inbounds i64, ptr %y, i64 %i\n  %po = getelementptr inbounds i64, ptr %out, i64 %i",
    "  %vx = load i64, ptr %px, align 8\n  %vy = load i64, ptr %py, align 8\n  %prod = mul i64 %vx, %alpha\n  %res = add i64 %prod, %vy\n  store i64 %res, ptr %po, align 8"
  ]
  let mapScaleAddBody := [
    "  %pi = getelementptr inbounds i64, ptr %in0, i64 %i\n  %po = getelementptr inbounds i64, ptr %out, i64 %i",
    "  %vi = load i64, ptr %pi, align 8\n  %prod = mul i64 %vi, %scale\n  %res = add i64 %prod, %bias\n  store i64 %res, ptr %po, align 8"
  ]
  let zipAddBody := [
    "  %p0 = getelementptr inbounds i64, ptr %in0, i64 %i\n  %p1 = getelementptr inbounds i64, ptr %in1, i64 %i\n  %po = getelementptr inbounds i64, ptr %out, i64 %i",
    "  %v0 = load i64, ptr %p0, align 8\n  %v1 = load i64, ptr %p1, align 8\n  %res = add i64 %v0, %v1\n  store i64 %res, ptr %po, align 8"
  ]
  let xorAssignBody := [
    "  %pd = getelementptr inbounds i64, ptr %dst, i64 %i\n  %ps = getelementptr inbounds i64, ptr %src, i64 %i",
    "  %vd = load i64, ptr %pd, align 8\n  %vs = load i64, ptr %ps, align 8\n  %vx = xor i64 %vd, %vs\n  store i64 %vx, ptr %pd, align 8"
  ]
  let mkSve2LoopFn (sve2Attr fnLoopMd sig : String) (splatLines vecBodyLines scalarBodyLines : List String) : String :=
    String.intercalate "\n" ([
      s!"define weak_odr dso_local void @{sig} {sve2Attr} \{",
      "entry:\n  %cmp0 = icmp eq i64 %n, 0\n  br i1 %cmp0, label %exit, label %preheader",
      "preheader:\n  %vscale = call i64 @llvm.vscale.i64()\n  %step = shl nuw nsw i64 %vscale, 1\n  %vec_min = icmp uge i64 %n, %step\n  br i1 %vec_min, label %vec.ph, label %scalar.ph",
      "vec.ph:\n  %n_mod = urem i64 %n, %step\n  %n_vec = sub nuw i64 %n, %n_mod"
    ] ++ splatLines ++ [
      "  br label %vec.body",
      "vec.body:\n  %iv = phi i64 [ 0, %vec.ph ], [ %iv_next, %vec.body ]"
    ] ++ vecBodyLines ++ [
      s!"  %iv_next = add nuw i64 %iv, %step\n  %vcond = icmp ult i64 %iv_next, %n_vec\n  br i1 %vcond, label %vec.body, label %vec.exit{fnLoopMd}",
      "vec.exit:\n  %vec_done = icmp eq i64 %n_vec, %n\n  br i1 %vec_done, label %exit, label %scalar.ph",
      "scalar.ph:\n  %s_start = phi i64 [ 0, %preheader ], [ %n_vec, %vec.exit ]\n  br label %loop",
      "loop:\n  %i = phi i64 [ %s_start, %scalar.ph ], [ %i_next, %loop ]"
    ] ++ scalarBodyLines ++ [
      "  %i_next = add nuw nsw i64 %i, 1\n  %done = icmp eq i64 %i_next, %n\n  br i1 %done, label %exit, label %loop, !llvm.loop !3",
      "exit:\n  ret void\n}"
    ])
  let mkDispatchFn (fnName paramSig callArgs : String) : String :=
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @{fnName}_dispatch({paramSig}, i64 %hwcaps) {attr} \{",
      "entry:",
      "  %sel = call i8 @leansys_select_isa(i64 %hwcaps, i64 895, i8 3, i8 3)",
      "  %use_sve2 = icmp eq i8 %sel, 3",
      "  br i1 %use_sve2, label %sve2, label %baseline",
      "sve2:",
      s!"  call void @{fnName}__sve2({callArgs})",
      "  ret void",
      "baseline:",
      s!"  call void @{fnName}__baseline({callArgs})",
      "  ret void",
      "}"
    ]
  let aarch64MultiVariantStr :=
    if target.isAArch64 then
      let sve2Attr := if optimized then "#3" else "#1"
      -- Explicit scalable-vector loops must not request a second vectorization pass.
      let sve2LoopMd := ", !llvm.loop !3"
      [ String.intercalate "\n" [
          s!"define weak_odr dso_local i8 @leansys_select_isa(i64 %detected, i64 %req_mask, i8 %req_var, i8 %max_var) {attr} \{",
          "entry:",
          "  %gt0 = icmp ugt i8 %req_var, 0",
          "  %le_max = icmp ule i8 %req_var, %max_var",
          "  %max_ok = icmp ule i8 %max_var, 4",
          "  %b0 = and i1 %gt0, %le_max",
          "  %b1 = and i1 %b0, %max_ok",
          "  %is1 = icmp eq i8 %req_var, 1",
          "  %is2 = icmp eq i8 %req_var, 2",
          "  %is3 = icmp eq i8 %req_var, 3",
          "  %is4 = icmp eq i8 %req_var, 4",
          "  %m4 = select i1 %is4, i64 927, i64 -1",
          "  %m3 = select i1 %is3, i64 895, i64 %m4",
          "  %m2 = select i1 %is2, i64 799, i64 %m3",
          "  %canon = select i1 %is1, i64 775, i64 %m2",
          "  %mask_eq = icmp eq i64 %req_mask, %canon",
          "  %masked = and i64 %detected, %req_mask",
          "  %caps_ok = icmp eq i64 %masked, %req_mask",
          "  %b2 = and i1 %b1, %mask_eq",
          "  %admit = and i1 %b2, %caps_ok",
          "  %sel = select i1 %admit, i8 %req_var, i8 0",
          "  ret i8 %sel",
          "}"
        ],
        mkCpuLoopFnWithAttr attr loopMd "lean_native_cpu_saxpy_u64__baseline(ptr noalias %out, ptr noalias %x, ptr noalias %y, i64 %alpha, i64 %n)" saxpyBody,
        mkSve2LoopFn sve2Attr sve2LoopMd "lean_native_cpu_saxpy_u64__sve2(ptr noalias %out, ptr noalias %x, ptr noalias %y, i64 %alpha, i64 %n)"
          [ "  %a_ins = insertelement <vscale x 2 x i64> poison, i64 %alpha, i64 0",
            "  %a_splat = shufflevector <vscale x 2 x i64> %a_ins, <vscale x 2 x i64> poison, <vscale x 2 x i32> zeroinitializer" ]
          [ "  %vpx = getelementptr inbounds i64, ptr %x, i64 %iv\n  %vpy = getelementptr inbounds i64, ptr %y, i64 %iv\n  %vpo = getelementptr inbounds i64, ptr %out, i64 %iv",
            "  %svx = load <vscale x 2 x i64>, ptr %vpx, align 8\n  %svy = load <vscale x 2 x i64>, ptr %vpy, align 8",
            "  %svprod = mul <vscale x 2 x i64> %svx, %a_splat\n  %svres = add <vscale x 2 x i64> %svprod, %svy\n  store <vscale x 2 x i64> %svres, ptr %vpo, align 8" ]
          saxpyBody,
        mkDispatchFn "lean_native_cpu_saxpy_u64" "ptr noalias %out, ptr noalias %x, ptr noalias %y, i64 %alpha, i64 %n" "ptr %out, ptr %x, ptr %y, i64 %alpha, i64 %n",
        mkCpuLoopFnWithAttr attr loopMd "lean_native_cpu_map_scale_add_u64__baseline(ptr noalias %out, ptr noalias %in0, i64 %scale, i64 %bias, i64 %n)" mapScaleAddBody,
        mkSve2LoopFn sve2Attr sve2LoopMd "lean_native_cpu_map_scale_add_u64__sve2(ptr noalias %out, ptr noalias %in0, i64 %scale, i64 %bias, i64 %n)"
          [ "  %s_ins = insertelement <vscale x 2 x i64> poison, i64 %scale, i64 0",
            "  %s_splat = shufflevector <vscale x 2 x i64> %s_ins, <vscale x 2 x i64> poison, <vscale x 2 x i32> zeroinitializer",
            "  %b_ins = insertelement <vscale x 2 x i64> poison, i64 %bias, i64 0",
            "  %b_splat = shufflevector <vscale x 2 x i64> %b_ins, <vscale x 2 x i64> poison, <vscale x 2 x i32> zeroinitializer" ]
          [ "  %vpi = getelementptr inbounds i64, ptr %in0, i64 %iv\n  %vpo = getelementptr inbounds i64, ptr %out, i64 %iv",
            "  %svi = load <vscale x 2 x i64>, ptr %vpi, align 8",
            "  %svprod = mul <vscale x 2 x i64> %svi, %s_splat\n  %svres = add <vscale x 2 x i64> %svprod, %b_splat\n  store <vscale x 2 x i64> %svres, ptr %vpo, align 8" ]
          mapScaleAddBody,
        mkDispatchFn "lean_native_cpu_map_scale_add_u64" "ptr noalias %out, ptr noalias %in0, i64 %scale, i64 %bias, i64 %n" "ptr %out, ptr %in0, i64 %scale, i64 %bias, i64 %n",
        mkCpuLoopFnWithAttr attr loopMd "lean_native_cpu_zip_add_u64__baseline(ptr noalias %out, ptr noalias %in0, ptr noalias %in1, i64 %n)" zipAddBody,
        mkSve2LoopFn sve2Attr sve2LoopMd "lean_native_cpu_zip_add_u64__sve2(ptr noalias %out, ptr noalias %in0, ptr noalias %in1, i64 %n)"
          []
          [ "  %vp0 = getelementptr inbounds i64, ptr %in0, i64 %iv\n  %vp1 = getelementptr inbounds i64, ptr %in1, i64 %iv\n  %vpo = getelementptr inbounds i64, ptr %out, i64 %iv",
            "  %sv0 = load <vscale x 2 x i64>, ptr %vp0, align 8\n  %sv1 = load <vscale x 2 x i64>, ptr %vp1, align 8",
            "  %svres = add <vscale x 2 x i64> %sv0, %sv1\n  store <vscale x 2 x i64> %svres, ptr %vpo, align 8" ]
          zipAddBody,
        mkDispatchFn "lean_native_cpu_zip_add_u64" "ptr noalias %out, ptr noalias %in0, ptr noalias %in1, i64 %n" "ptr %out, ptr %in0, ptr %in1, i64 %n",
        mkCpuLoopFnWithAttr attr loopMd "lean_native_cpu_xor_assign_u64__baseline(ptr noalias %dst, ptr noalias %src, i64 %n)" xorAssignBody,
        mkSve2LoopFn sve2Attr sve2LoopMd "lean_native_cpu_xor_assign_u64__sve2(ptr noalias %dst, ptr noalias %src, i64 %n)"
          []
          [ "  %vpd = getelementptr inbounds i64, ptr %dst, i64 %iv\n  %vps = getelementptr inbounds i64, ptr %src, i64 %iv",
            "  %svd = load <vscale x 2 x i64>, ptr %vpd, align 8\n  %svs = load <vscale x 2 x i64>, ptr %vps, align 8",
            "  %svx = xor <vscale x 2 x i64> %svd, %svs\n  store <vscale x 2 x i64> %svx, ptr %vpd, align 8" ]
          xorAssignBody,
        mkDispatchFn "lean_native_cpu_xor_assign_u64" "ptr noalias %dst, ptr noalias %src, i64 %n" "ptr %dst, ptr %src, i64 %n"
      ]
    else []
  String.intercalate "\n\n" ([
    String.intercalate "\n" [
      "; --- LeanNative Runtime Intrinsics & C ABI Entrypoints ---",
      "declare i1 @llvm.expect.i1(i1, i1) #2" ++ (if clmulDecl.isEmpty then "" else "\n" ++ clmulDecl),
      "declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64) #2\ndeclare { i64, i1 } @llvm.usub.with.overflow.i64(i64, i64) #2",
      "declare { i256, i1 } @llvm.uadd.with.overflow.i256(i256, i256) #2\ndeclare { i256, i1 } @llvm.usub.with.overflow.i256(i256, i256) #2\ndeclare { i256, i1 } @llvm.umul.with.overflow.i256(i256, i256) #2",
      "declare i256 @llvm.ctlz.i256(i256, i1 immarg) #2\ndeclare void @llvm.trap()",
      "declare void @lean_native_evm_sload(ptr, ptr, ptr)\ndeclare void @lean_native_evm_sstore(ptr, ptr, ptr)\ndeclare i64 @lean_native_trm_matryoshka_parity_u64(i64)",
      (if target.isILP32 then "declare noalias ptr @malloc(i32 noundef)" else "declare noalias ptr @malloc(i64 noundef)") ++
        "\ndeclare void @free(ptr noundef)\ndeclare void @abort() noreturn nounwind\n" ++ decRefColdDecl ++
        (if target.isILP32 then "" else "\n" ++ incRefHugeNDecl ++ "\n" ++
          String.intercalate "\n" (hostedAllocExternDeclsFor target) ++ "\n" ++
          String.intercalate "\n" hostedLiteralExternDecls) ++
        "\ndeclare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg)"
    ],
    mkU256LimbOpFn "lean_native_u256_uadd_limbs" "uadd",
    mkU256LimbOpFn "lean_native_u256_usub_limbs" "usub",
    String.intercalate "\n" (incFnLines attr target.isILP32),
    String.intercalate "\n" (decFnLines attr target.isILP32)] ++
    (if target.isILP32 then [] else [String.intercalate "\n" (allocRawFnLines attr)]) ++ [
    -- H3.2 Batch 2A (Slice 36): unified 3-priority `lean_alloc_ctor` & symmetric `lean_native_free_obj`.
    String.intercalate "\n" (allocCtorFnLinesFor attr target),
    String.intercalate "\n" (freeObjFnLines attr target.isILP32),
    String.intercalate "\n" (decObjFnLines attr target.isILP32),
    s!"define weak_odr dso_local void @lean_native_ctor_set(ptr %o, i64 %i, ptr %v) {attr} \{\nentry:\n" ++
      "  %w = shl i64 %i, 3\n  %off = add i64 %w, 8\n  %a = getelementptr inbounds i8, ptr %o, i64 %off\n  store ptr %v, ptr %a, align 8\n  ret void\n}",
    s!"define weak_odr dso_local void @lean_native_ctor_set_scalar(ptr %o, i64 %i, i64 %v) {attr} \{\nentry:\n" ++
      "  %ota = getelementptr inbounds i8, ptr %o, i64 6\n  %n8 = load i8, ptr %ota, align 1\n  %n = zext i8 %n8 to i64\n" ++
      "  %s = add i64 %n, %i\n  %w = shl i64 %s, 3\n  %off = add i64 %w, 8\n  %a = getelementptr inbounds i8, ptr %o, i64 %off\n" ++
      "  store i64 %v, ptr %a, align 8\n  ret void\n}",
    s!"define weak_odr dso_local void @lean_native_ctor_set_tag(ptr %o, i64 %t) {attr} \{\nentry:\n" ++
      "  %a = getelementptr inbounds i8, ptr %o, i64 7\n  %t8 = trunc i64 %t to i8\n  store i8 %t8, ptr %a, align 1\n  ret void\n}",
    s!"define weak_odr dso_local void @lean_native_del_obj(ptr %o) {attr} \{\nentry:\n  call void @lean_native_free_obj(ptr %o)\n  ret void\n}",
    String.intercalate "\n" (ctorTagFnLines attr),
    s!"define weak_odr dso_local ptr @lean_native_box_u64(i64 %val) {attr} \{\nentry:\n  %sh = shl i64 %val, 1\n  %tagged = or i64 %sh, 1\n  %p = inttoptr i64 %tagged to ptr\n  ret ptr %p\n}",
    s!"define weak_odr dso_local i64 @lean_native_unbox_u64(ptr %boxed) {attr} \{\nentry:\n  %i = ptrtoint ptr %boxed to i64\n  %v = lshr i64 %i, 1\n  ret i64 %v\n}",
    mkEnsureExclFn "lean_native_ensure_exclusive" true 3,
    mkEnsureExclFn "lean_native_ensure_exclusive_uninit" false 3,
    mkEnsureExclFn "lean_native_ensure_exclusive_e1" true 0,
    mkEnsureExclFn "lean_native_ensure_exclusive_uninit_e1" false 0,
    mkEnsureExclFn "lean_native_ensure_exclusive_e2" true 1,
    mkEnsureExclFn "lean_native_ensure_exclusive_uninit_e2" false 1,
    mkEnsureExclFn "lean_native_ensure_exclusive_e4" true 2,
    mkEnsureExclFn "lean_native_ensure_exclusive_uninit_e4" false 2,
    mkCpuLoopFn "lean_native_cpu_saxpy_u64(ptr noalias %out, ptr noalias %x, ptr noalias %y, i64 %alpha, i64 %n)" saxpyBody,
    mkCpuLoopFn "lean_native_cpu_map_scale_add_u64(ptr noalias %out, ptr noalias %in0, i64 %scale, i64 %bias, i64 %n)" [
      "  %pi = getelementptr inbounds i64, ptr %in0, i64 %i\n  %po = getelementptr inbounds i64, ptr %out, i64 %i",
      "  %vi = load i64, ptr %pi, align 8\n  %prod = mul i64 %vi, %scale\n  %res = add i64 %prod, %bias\n  store i64 %res, ptr %po, align 8"
    ],
    mkCpuLoopFn "lean_native_cpu_zip_add_u64(ptr noalias %out, ptr noalias %in0, ptr noalias %in1, i64 %n)" [
      "  %p0 = getelementptr inbounds i64, ptr %in0, i64 %i\n  %p1 = getelementptr inbounds i64, ptr %in1, i64 %i\n  %po = getelementptr inbounds i64, ptr %out, i64 %i",
      "  %v0 = load i64, ptr %p0, align 8\n  %v1 = load i64, ptr %p1, align 8\n  %res = add i64 %v0, %v1\n  store i64 %res, ptr %po, align 8"
    ],
    mkCpuLoopFn "lean_native_cpu_xor_assign_u64(ptr noalias %dst, ptr noalias %src, i64 %n)" [
      "  %pd = getelementptr inbounds i64, ptr %dst, i64 %i\n  %ps = getelementptr inbounds i64, ptr %src, i64 %i",
      "  %vd = load i64, ptr %pd, align 8\n  %vs = load i64, ptr %ps, align 8\n  %vx = xor i64 %vd, %vs\n  store i64 %vx, ptr %pd, align 8"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_swscale_down2x2_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcStride, i64 noundef %dstW, i64 noundef %dstH) {attr} \{",
      "entry:\n  %cmp_h = icmp eq i64 %dstH, 0\n  %cmp_w = icmp eq i64 %dstW, 0\n  %empty = or i1 %cmp_h, %cmp_w\n  br i1 %empty, label %exit, label %outer.ph",
      "outer.ph:\n  %vec_end = and i64 %dstW, -16\n  %has_vec = icmp uge i64 %dstW, 16\n  br label %outer.body",
      "outer.body:\n  %dy = phi i64 [ 0, %outer.ph ], [ %dy_next, %outer.latch ]\n  %sy0 = shl nuw i64 %dy, 1\n  %sy1 = or i64 %sy0, 1\n  %r0_off = mul nuw i64 %sy0, %srcStride\n  %r1_off = mul nuw i64 %sy1, %srcStride\n  %dst_off = mul nuw i64 %dy, %dstW\n  %r0_ptr = getelementptr inbounds i8, ptr %src, i64 %r0_off\n  %r1_ptr = getelementptr inbounds i8, ptr %src, i64 %r1_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %dst_off\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %vdx = phi i64 [ 0, %outer.body ], [ %vdx_next, %vec.body ]\n  %vsx0 = shl nuw i64 %vdx, 1\n  %vsx1 = add nuw i64 %vsx0, 16\n  %vp00 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx0\n  %vp01 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx1\n  %vp10 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx0\n  %vp11 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx1\n  %vr0_lo = load <16 x i8>, ptr %vp00, align 1\n  %vr0_hi = load <16 x i8>, ptr %vp01, align 1\n  %vr1_lo = load <16 x i8>, ptr %vp10, align 1\n  %vr1_hi = load <16 x i8>, ptr %vp11, align 1",
      "  %r0_even = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>",
      "  %r0_odd  = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>",
      "  %r1_even = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>",
      "  %r1_odd  = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>",
      "  %z00 = zext <16 x i8> %r0_even to <16 x i16>\n  %z01 = zext <16 x i8> %r0_odd to <16 x i16>\n  %z10 = zext <16 x i8> %r1_even to <16 x i16>\n  %z11 = zext <16 x i8> %r1_odd to <16 x i16>",
      "  %vs0 = add nuw nsw <16 x i16> %z00, %z01\n  %vs1 = add nuw nsw <16 x i16> %z10, %z11\n  %vsum = add nuw nsw <16 x i16> %vs0, %vs1",
      "  %vrnd = add nuw nsw <16 x i16> %vsum, <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>",
      "  %vavg = lshr <16 x i16> %vrnd, <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>",
      "  %vout = trunc <16 x i16> %vavg to <16 x i8>\n  %vdst_p = getelementptr inbounds i8, ptr %dst_row, i64 %vdx\n  store <16 x i8> %vout, ptr %vdst_p, align 1",
      "  %vdx_next = add nuw i64 %vdx, 16\n  %vdone = icmp eq i64 %vdx_next, %vec_end\n  br i1 %vdone, label %scalar.check, label %vec.body, !llvm.loop !6",
      "scalar.check:\n  %dx_start = phi i64 [ 0, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %dstW\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %dx = phi i64 [ %dx_start, %scalar.check ], [ %dx_next, %inner.body ]\n  %sx0 = shl nuw i64 %dx, 1\n  %sx1 = or i64 %sx0, 1\n  %p00_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx0\n  %p01_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx1\n  %p10_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx0\n  %p11_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx1\n  %b00 = load i8, ptr %p00_ptr, align 1\n  %b01 = load i8, ptr %p01_ptr, align 1\n  %b10 = load i8, ptr %p10_ptr, align 1\n  %b11 = load i8, ptr %p11_ptr, align 1\n  %u00 = zext i8 %b00 to i32\n  %u01 = zext i8 %b01 to i32\n  %u10 = zext i8 %b10 to i32\n  %u11 = zext i8 %b11 to i32\n  %s0 = add nuw nsw i32 %u00, %u01\n  %s1 = add nuw nsw i32 %u10, %u11\n  %sum = add nuw nsw i32 %s0, %s1\n  %rnd = add nuw nsw i32 %sum, 2\n  %avg = lshr i32 %rnd, 2\n  %out_b = trunc i32 %avg to i8\n  %dst_ptr = getelementptr inbounds i8, ptr %dst_row, i64 %dx\n  store i8 %out_b, ptr %dst_ptr, align 1\n  %dx_next = add nuw i64 %dx, 1\n  %done_x = icmp eq i64 %dx_next, %dstW\n  br i1 %done_x, label %outer.latch, label %inner.body",
      "outer.latch:\n  %dy_next = add nuw i64 %dy, 1\n  %done_y = icmp eq i64 %dy_next, %dstH\n  br i1 %done_y, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_swscale_down2x2_fused_eq_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcStride, i64 noundef %dstW, i64 noundef %dstH, i64 noundef %contrastQ8_64, i64 noundef %brightness64) {attr} \{",
      "entry:\n  %is_id_c = icmp eq i64 %contrastQ8_64, 256\n  %is_id_b = icmp eq i64 %brightness64, 0\n  %is_id = and i1 %is_id_c, %is_id_b\n  br i1 %is_id, label %fast_id, label %chk_empty",
      "fast_id:\n  call void @lean_native_swscale_down2x2_u8(ptr %dst, ptr %src, i64 %srcStride, i64 %dstW, i64 %dstH)\n  ret void",
      "chk_empty:\n  %cmp_h = icmp eq i64 %dstH, 0\n  %cmp_w = icmp eq i64 %dstW, 0\n  %empty = or i1 %cmp_h, %cmp_w\n  br i1 %empty, label %exit, label %outer.ph",
      "outer.ph:\n  %cQ8 = trunc i64 %contrastQ8_64 to i32\n  %brt = trunc i64 %brightness64 to i32\n  %vec_end = and i64 %dstW, -16\n  %has_vec = icmp uge i64 %dstW, 16\n  %vcQ8_seed = insertelement <16 x i32> poison, i32 %cQ8, i64 0\n  %vcQ8 = shufflevector <16 x i32> %vcQ8_seed, <16 x i32> poison, <16 x i32> zeroinitializer\n  %vbrt_seed = insertelement <16 x i32> poison, i32 %brt, i64 0\n  %vbrt = shufflevector <16 x i32> %vbrt_seed, <16 x i32> poison, <16 x i32> zeroinitializer\n  br label %outer.body",
      "outer.body:\n  %dy = phi i64 [ 0, %outer.ph ], [ %dy_next, %outer.latch ]\n  %sy0 = shl nuw i64 %dy, 1\n  %sy1 = or i64 %sy0, 1\n  %r0_off = mul nuw i64 %sy0, %srcStride\n  %r1_off = mul nuw i64 %sy1, %srcStride\n  %dst_off = mul nuw i64 %dy, %dstW\n  %r0_ptr = getelementptr inbounds i8, ptr %src, i64 %r0_off\n  %r1_ptr = getelementptr inbounds i8, ptr %src, i64 %r1_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %dst_off\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %vdx = phi i64 [ 0, %outer.body ], [ %vdx_next, %vec.body ]\n  %vsx0 = shl nuw i64 %vdx, 1\n  %vsx1 = add nuw i64 %vsx0, 16\n  %vp00 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx0\n  %vp01 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx1\n  %vp10 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx0\n  %vp11 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx1\n  %vr0_lo = load <16 x i8>, ptr %vp00, align 1\n  %vr0_hi = load <16 x i8>, ptr %vp01, align 1\n  %vr1_lo = load <16 x i8>, ptr %vp10, align 1\n  %vr1_hi = load <16 x i8>, ptr %vp11, align 1\n  %r0_even = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>\n  %r0_odd  = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>\n  %r1_even = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>\n  %r1_odd  = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>\n  %z00 = zext <16 x i8> %r0_even to <16 x i16>\n  %z01 = zext <16 x i8> %r0_odd to <16 x i16>\n  %z10 = zext <16 x i8> %r1_even to <16 x i16>\n  %z11 = zext <16 x i8> %r1_odd to <16 x i16>\n  %vs0 = add nuw nsw <16 x i16> %z00, %z01\n  %vs1 = add nuw nsw <16 x i16> %z10, %z11\n  %vsum = add nuw nsw <16 x i16> %vs0, %vs1\n  %vrnd = add nuw nsw <16 x i16> %vsum, <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>\n  %vavg16 = lshr <16 x i16> %vrnd, <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>\n  %vavg32 = zext <16 x i16> %vavg16 to <16 x i32>\n  %vcnt = sub <16 x i32> %vavg32, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>\n  %vmulc = mul <16 x i32> %vcnt, %vcQ8\n  %vrndc = add <16 x i32> %vmulc, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>\n  %vshrc = ashr <16 x i32> %vrndc, <i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8>\n  %vadd128 = add <16 x i32> %vshrc, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>\n  %vscaled = add <16 x i32> %vadd128, %vbrt\n  %vlt0 = icmp slt <16 x i32> %vscaled, zeroinitializer\n  %vgt255 = icmp sgt <16 x i32> %vscaled, <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>\n  %vcl0 = select <16 x i1> %vlt0, <16 x i32> zeroinitializer, <16 x i32> %vscaled\n  %vcl = select <16 x i1> %vgt255, <16 x i32> <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>, <16 x i32> %vcl0\n  %vout = trunc <16 x i32> %vcl to <16 x i8>\n  %vdst_p = getelementptr inbounds i8, ptr %dst_row, i64 %vdx\n  store <16 x i8> %vout, ptr %vdst_p, align 1\n  %vdx_next = add nuw i64 %vdx, 16\n  %vdone = icmp eq i64 %vdx_next, %vec_end\n  br i1 %vdone, label %scalar.check, label %vec.body, !llvm.loop !6\nscalar.check:\n  %dx_start = phi i64 [ 0, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %dstW\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %dx = phi i64 [ %dx_start, %scalar.check ], [ %dx_next, %inner.body ]\n  %sx0 = shl nuw i64 %dx, 1\n  %sx1 = or i64 %sx0, 1\n  %p00_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx0\n  %p01_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx1\n  %p10_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx0\n  %p11_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx1\n  %b00 = load i8, ptr %p00_ptr, align 1\n  %b01 = load i8, ptr %p01_ptr, align 1\n  %b10 = load i8, ptr %p10_ptr, align 1\n  %b11 = load i8, ptr %p11_ptr, align 1\n  %u00 = zext i8 %b00 to i32\n  %u01 = zext i8 %b01 to i32\n  %u10 = zext i8 %b10 to i32\n  %u11 = zext i8 %b11 to i32\n  %s0 = add nuw nsw i32 %u00, %u01\n  %s1 = add nuw nsw i32 %u10, %u11\n  %sum = add nuw nsw i32 %s0, %s1\n  %rnd = add nuw nsw i32 %sum, 2\n  %avg = lshr i32 %rnd, 2\n  %cnt = sub nsw i32 %avg, 128\n  %mulc = mul i32 %cnt, %cQ8\n  %rndc = add i32 %mulc, 128\n  %shrc = ashr i32 %rndc, 8\n  %add128 = add i32 %shrc, 128\n  %scaled = add i32 %add128, %brt\n  %lt0 = icmp slt i32 %scaled, 0\n  %gt255 = icmp sgt i32 %scaled, 255\n  %cl0 = select i1 %lt0, i32 0, i32 %scaled\n  %cl = select i1 %gt255, i32 255, i32 %cl0\n  %out_b = trunc i32 %cl to i8\n  %dst_ptr = getelementptr inbounds i8, ptr %dst_row, i64 %dx\n  store i8 %out_b, ptr %dst_ptr, align 1\n  %dx_next = add nuw i64 %dx, 1\n  %done_x = icmp eq i64 %dx_next, %dstW\n  br i1 %done_x, label %outer.latch, label %inner.body",
      "outer.latch:\n  %dy_next = add nuw i64 %dy, 1\n  %done_y = icmp eq i64 %dy_next, %dstH\n  br i1 %done_y, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_swscale_down3x3_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcW, i64 noundef %dstW, i64 noundef %dstH) {attr} \{",
      "entry:\n  %cmp_h = icmp eq i64 %dstH, 0\n  %cmp_w = icmp eq i64 %dstW, 0\n  %empty = or i1 %cmp_h, %cmp_w\n  br i1 %empty, label %exit, label %outer.ph",
      "outer.ph:\n  %vec_end = and i64 %dstW, -8\n  %has_vec = icmp uge i64 %dstW, 8\n  br label %outer.body",
      "outer.body:\n  %dy = phi i64 [ 0, %outer.ph ], [ %dy_next, %outer.latch ]\n  %sy0 = mul nuw i64 %dy, 3\n  %sy1 = add nuw i64 %sy0, 1\n  %sy2 = add nuw i64 %sy0, 2\n  %r0_off = mul nuw i64 %sy0, %srcW\n  %r1_off = mul nuw i64 %sy1, %srcW\n  %r2_off = mul nuw i64 %sy2, %srcW\n  %dst_off = mul nuw i64 %dy, %dstW\n  %r0_ptr = getelementptr inbounds i8, ptr %src, i64 %r0_off\n  %r1_ptr = getelementptr inbounds i8, ptr %src, i64 %r1_off\n  %r2_ptr = getelementptr inbounds i8, ptr %src, i64 %r2_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %dst_off\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %vdx = phi i64 [ 0, %outer.body ], [ %vdx_next, %vec.body ]\n  %vsx0 = mul nuw i64 %vdx, 3\n  %vsx1 = add nuw i64 %vsx0, 16\n  %vp00 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx0\n  %vp01 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx1\n  %vp10 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx0\n  %vp11 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx1\n  %vp20 = getelementptr inbounds i8, ptr %r2_ptr, i64 %vsx0\n  %vp21 = getelementptr inbounds i8, ptr %r2_ptr, i64 %vsx1",
      "  %vr0_lo = load <16 x i8>, ptr %vp00, align 1\n  %vr0_hi8 = load <8 x i8>, ptr %vp01, align 1\n  %vr0_hi = shufflevector <8 x i8> %vr0_hi8, <8 x i8> poison, <16 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef>",
      "  %vr1_lo = load <16 x i8>, ptr %vp10, align 1\n  %vr1_hi8 = load <8 x i8>, ptr %vp11, align 1\n  %vr1_hi = shufflevector <8 x i8> %vr1_hi8, <8 x i8> poison, <16 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef>",
      "  %vr2_lo = load <16 x i8>, ptr %vp20, align 1\n  %vr2_hi8 = load <8 x i8>, ptr %vp21, align 1\n  %vr2_hi = shufflevector <8 x i8> %vr2_hi8, <8 x i8> poison, <16 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef>",
      "  %r0_c0 = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <8 x i32> <i32 0, i32 3, i32 6, i32 9, i32 12, i32 15, i32 18, i32 21>\n  %r0_c1 = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <8 x i32> <i32 1, i32 4, i32 7, i32 10, i32 13, i32 16, i32 19, i32 22>\n  %r0_c2 = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <8 x i32> <i32 2, i32 5, i32 8, i32 11, i32 14, i32 17, i32 20, i32 23>",
      "  %r1_c0 = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <8 x i32> <i32 0, i32 3, i32 6, i32 9, i32 12, i32 15, i32 18, i32 21>\n  %r1_c1 = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <8 x i32> <i32 1, i32 4, i32 7, i32 10, i32 13, i32 16, i32 19, i32 22>\n  %r1_c2 = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <8 x i32> <i32 2, i32 5, i32 8, i32 11, i32 14, i32 17, i32 20, i32 23>",
      "  %r2_c0 = shufflevector <16 x i8> %vr2_lo, <16 x i8> %vr2_hi, <8 x i32> <i32 0, i32 3, i32 6, i32 9, i32 12, i32 15, i32 18, i32 21>\n  %r2_c1 = shufflevector <16 x i8> %vr2_lo, <16 x i8> %vr2_hi, <8 x i32> <i32 1, i32 4, i32 7, i32 10, i32 13, i32 16, i32 19, i32 22>\n  %r2_c2 = shufflevector <16 x i8> %vr2_lo, <16 x i8> %vr2_hi, <8 x i32> <i32 2, i32 5, i32 8, i32 11, i32 14, i32 17, i32 20, i32 23>",
      "  %z00 = zext <8 x i8> %r0_c0 to <8 x i16>\n  %z01 = zext <8 x i8> %r0_c1 to <8 x i16>\n  %z02 = zext <8 x i8> %r0_c2 to <8 x i16>\n  %z10 = zext <8 x i8> %r1_c0 to <8 x i16>\n  %z11 = zext <8 x i8> %r1_c1 to <8 x i16>\n  %z12 = zext <8 x i8> %r1_c2 to <8 x i16>\n  %z20 = zext <8 x i8> %r2_c0 to <8 x i16>\n  %z21 = zext <8 x i8> %r2_c1 to <8 x i16>\n  %z22 = zext <8 x i8> %r2_c2 to <8 x i16>",
      "  %s0a = add nuw nsw <8 x i16> %z00, %z01\n  %s0 = add nuw nsw <8 x i16> %s0a, %z02\n  %s1a = add nuw nsw <8 x i16> %z10, %z11\n  %s1 = add nuw nsw <8 x i16> %s1a, %z12\n  %s2a = add nuw nsw <8 x i16> %z20, %z21\n  %s2 = add nuw nsw <8 x i16> %s2a, %z22\n  %s01 = add nuw nsw <8 x i16> %s0, %s1\n  %sum9 = add nuw nsw <8 x i16> %s01, %s2\n  %sum32 = zext <8 x i16> %sum9 to <8 x i32>",
      "  %rnd = add nuw nsw <8 x i32> %sum32, <i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4>\n  %prod = mul nuw nsw <8 x i32> %rnd, <i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282>\n  %avg = lshr <8 x i32> %prod, <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>",
      "  %vout = trunc <8 x i32> %avg to <8 x i8>\n  %vdst_p = getelementptr inbounds i8, ptr %dst_row, i64 %vdx\n  store <8 x i8> %vout, ptr %vdst_p, align 1\n  %vdx_next = add nuw i64 %vdx, 8\n  %vdone = icmp eq i64 %vdx_next, %vec_end\n  br i1 %vdone, label %scalar.check, label %vec.body, !llvm.loop !6",
      "scalar.check:\n  %dx_start = phi i64 [ 0, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %dstW\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %dx = phi i64 [ %dx_start, %scalar.check ], [ %dx_next, %inner.body ]\n  %sx0 = mul nuw i64 %dx, 3\n  %sx1 = add nuw i64 %sx0, 1\n  %sx2 = add nuw i64 %sx0, 2\n  %p00_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx0\n  %p01_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx1\n  %p02_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx2\n  %p10_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx0\n  %p11_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx1\n  %p12_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx2\n  %p20_ptr = getelementptr inbounds i8, ptr %r2_ptr, i64 %sx0\n  %p21_ptr = getelementptr inbounds i8, ptr %r2_ptr, i64 %sx1\n  %p22_ptr = getelementptr inbounds i8, ptr %r2_ptr, i64 %sx2\n  %b00 = load i8, ptr %p00_ptr, align 1\n  %b01 = load i8, ptr %p01_ptr, align 1\n  %b02 = load i8, ptr %p02_ptr, align 1\n  %b10 = load i8, ptr %p10_ptr, align 1\n  %b11 = load i8, ptr %p11_ptr, align 1\n  %b12 = load i8, ptr %p12_ptr, align 1\n  %b20 = load i8, ptr %p20_ptr, align 1\n  %b21 = load i8, ptr %p21_ptr, align 1\n  %b22 = load i8, ptr %p22_ptr, align 1\n  %u00 = zext i8 %b00 to i32\n  %u01 = zext i8 %b01 to i32\n  %u02 = zext i8 %b02 to i32\n  %u10 = zext i8 %b10 to i32\n  %u11 = zext i8 %b11 to i32\n  %u12 = zext i8 %b12 to i32\n  %u20 = zext i8 %b20 to i32\n  %u21 = zext i8 %b21 to i32\n  %u22 = zext i8 %b22 to i32\n  %sr0a = add nuw nsw i32 %u00, %u01\n  %sr0 = add nuw nsw i32 %sr0a, %u02\n  %sr1a = add nuw nsw i32 %u10, %u11\n  %sr1 = add nuw nsw i32 %sr1a, %u12\n  %sr2a = add nuw nsw i32 %u20, %u21\n  %sr2 = add nuw nsw i32 %sr2a, %u22\n  %sr01 = add nuw nsw i32 %sr0, %sr1\n  %ssum9 = add nuw nsw i32 %sr01, %sr2\n  %srnd = add nuw nsw i32 %ssum9, 4\n  %sprod = mul nuw nsw i32 %srnd, 7282\n  %savg = lshr i32 %sprod, 16\n  %out_b = trunc i32 %savg to i8\n  %dst_ptr = getelementptr inbounds i8, ptr %dst_row, i64 %dx\n  store i8 %out_b, ptr %dst_ptr, align 1\n  %dx_next = add nuw i64 %dx, 1\n  %done_x = icmp eq i64 %dx_next, %dstW\n  br i1 %done_x, label %outer.latch, label %inner.body",
      "outer.latch:\n  %dy_next = add nuw i64 %dy, 1\n  %done_y = icmp eq i64 %dy_next, %dstH\n  br i1 %done_y, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_swscale_down3to2_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcW, i64 noundef %dstW, i64 noundef %dstH) {attr} \{",
      "entry:\n  %cmp_h = icmp eq i64 %dstH, 0\n  %cmp_w = icmp eq i64 %dstW, 0\n  %empty = or i1 %cmp_h, %cmp_w\n  br i1 %empty, label %exit, label %outer.ph",
      "outer.ph:\n  %vec_end = and i64 %dstW, -16\n  %has_vec = icmp uge i64 %dstW, 16\n  br label %outer.body",
      "outer.body:\n  %dy = phi i64 [ 0, %outer.ph ], [ %dy_next, %outer.latch ]\n  %dy_half = lshr i64 %dy, 1\n  %sy_base = mul nuw i64 %dy_half, 3\n  %dy_odd = and i64 %dy, 1\n  %is_odd_y = icmp ne i64 %dy_odd, 0\n  %syA = add nuw i64 %sy_base, %dy_odd\n  %syB = add nuw i64 %syA, 1\n  %rA_off = mul nuw i64 %syA, %srcW\n  %rB_off = mul nuw i64 %syB, %srcW\n  %dst_off = mul nuw i64 %dy, %dstW\n  %rA_ptr = getelementptr inbounds i8, ptr %src, i64 %rA_off\n  %rB_ptr = getelementptr inbounds i8, ptr %src, i64 %rB_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %dst_off\n  %vwA = select i1 %is_odd_y, <16 x i16> <i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1>, <16 x i16> <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>\n  %vwB = select i1 %is_odd_y, <16 x i16> <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>, <16 x i16> <i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1>\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %vdx = phi i64 [ 0, %outer.body ], [ %vdx_next, %vec.body ]\n  %vdx_half = lshr i64 %vdx, 1\n  %vsx0 = mul nuw i64 %vdx_half, 3\n  %vsx1 = add nuw i64 %vsx0, 16\n  %vpA0 = getelementptr inbounds i8, ptr %rA_ptr, i64 %vsx0\n  %vpA1 = getelementptr inbounds i8, ptr %rA_ptr, i64 %vsx1\n  %vpB0 = getelementptr inbounds i8, ptr %rB_ptr, i64 %vsx0\n  %vpB1 = getelementptr inbounds i8, ptr %rB_ptr, i64 %vsx1",
      "  %vrA_lo = load <16 x i8>, ptr %vpA0, align 1\n  %vrA_hi8 = load <8 x i8>, ptr %vpA1, align 1\n  %vrA_hi = shufflevector <8 x i8> %vrA_hi8, <8 x i8> poison, <16 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef>",
      "  %vrB_lo = load <16 x i8>, ptr %vpB0, align 1\n  %vrB_hi8 = load <8 x i8>, ptr %vpB1, align 1\n  %vrB_hi = shufflevector <8 x i8> %vrB_hi8, <8 x i8> poison, <16 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef>",
      "  %rA_c0 = shufflevector <16 x i8> %vrA_lo, <16 x i8> %vrA_hi, <16 x i32> <i32 0, i32 1, i32 3, i32 4, i32 6, i32 7, i32 9, i32 10, i32 12, i32 13, i32 15, i32 16, i32 18, i32 19, i32 21, i32 22>\n  %rA_c1 = shufflevector <16 x i8> %vrA_lo, <16 x i8> %vrA_hi, <16 x i32> <i32 1, i32 2, i32 4, i32 5, i32 7, i32 8, i32 10, i32 11, i32 13, i32 14, i32 16, i32 17, i32 19, i32 20, i32 22, i32 23>",
      "  %rB_c0 = shufflevector <16 x i8> %vrB_lo, <16 x i8> %vrB_hi, <16 x i32> <i32 0, i32 1, i32 3, i32 4, i32 6, i32 7, i32 9, i32 10, i32 12, i32 13, i32 15, i32 16, i32 18, i32 19, i32 21, i32 22>\n  %rB_c1 = shufflevector <16 x i8> %vrB_lo, <16 x i8> %vrB_hi, <16 x i32> <i32 1, i32 2, i32 4, i32 5, i32 7, i32 8, i32 10, i32 11, i32 13, i32 14, i32 16, i32 17, i32 19, i32 20, i32 22, i32 23>",
      "  %zA0 = zext <16 x i8> %rA_c0 to <16 x i16>\n  %zA1 = zext <16 x i8> %rA_c1 to <16 x i16>\n  %zB0 = zext <16 x i8> %rB_c0 to <16 x i16>\n  %zB1 = zext <16 x i8> %rB_c1 to <16 x i16>",
      "  %mA0 = mul nuw nsw <16 x i16> %zA0, <i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1>\n  %mA1 = mul nuw nsw <16 x i16> %zA1, <i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2>\n  %rowA_h = add nuw nsw <16 x i16> %mA0, %mA1",
      "  %mB0 = mul nuw nsw <16 x i16> %zB0, <i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1>\n  %mB1 = mul nuw nsw <16 x i16> %zB1, <i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2>\n  %rowB_h = add nuw nsw <16 x i16> %mB0, %mB1",
      "  %wrowA = mul nuw nsw <16 x i16> %rowA_h, %vwA\n  %wrowB = mul nuw nsw <16 x i16> %rowB_h, %vwB\n  %sum9 = add nuw nsw <16 x i16> %wrowA, %wrowB\n  %sum32 = zext <16 x i16> %sum9 to <16 x i32>",
      "  %rnd = add nuw nsw <16 x i32> %sum32, <i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4>\n  %prod = mul nuw nsw <16 x i32> %rnd, <i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282>\n  %avg = lshr <16 x i32> %prod, <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>",
      "  %vout = trunc <16 x i32> %avg to <16 x i8>\n  %vdst_p = getelementptr inbounds i8, ptr %dst_row, i64 %vdx\n  store <16 x i8> %vout, ptr %vdst_p, align 1\n  %vdx_next = add nuw i64 %vdx, 16\n  %vdone = icmp eq i64 %vdx_next, %vec_end\n  br i1 %vdone, label %scalar.check, label %vec.body, !llvm.loop !6",
      "scalar.check:\n  %dx_start = phi i64 [ 0, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %dstW\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %dx = phi i64 [ %dx_start, %scalar.check ], [ %dx_next, %inner.body ]\n  %dx_half = lshr i64 %dx, 1\n  %sx_base = mul nuw i64 %dx_half, 3\n  %dx_odd = and i64 %dx, 1\n  %is_odd_x = icmp ne i64 %dx_odd, 0\n  %sxA = add nuw i64 %sx_base, %dx_odd\n  %sxB = add nuw i64 %sxA, 1\n  %p00_ptr = getelementptr inbounds i8, ptr %rA_ptr, i64 %sxA\n  %p01_ptr = getelementptr inbounds i8, ptr %rA_ptr, i64 %sxB\n  %p10_ptr = getelementptr inbounds i8, ptr %rB_ptr, i64 %sxA\n  %p11_ptr = getelementptr inbounds i8, ptr %rB_ptr, i64 %sxB\n  %b00 = load i8, ptr %p00_ptr, align 1\n  %b01 = load i8, ptr %p01_ptr, align 1\n  %b10 = load i8, ptr %p10_ptr, align 1\n  %b11 = load i8, ptr %p11_ptr, align 1\n  %u00 = zext i8 %b00 to i32\n  %u01 = zext i8 %b01 to i32\n  %u10 = zext i8 %b10 to i32\n  %u11 = zext i8 %b11 to i32\n  %u00_2 = shl nuw nsw i32 %u00, 1\n  %u01_2 = shl nuw nsw i32 %u01, 1\n  %u10_2 = shl nuw nsw i32 %u10, 1\n  %u11_2 = shl nuw nsw i32 %u11, 1\n  %rA_even = add nuw nsw i32 %u00_2, %u01\n  %rA_odd  = add nuw nsw i32 %u00, %u01_2\n  %rB_even = add nuw nsw i32 %u10_2, %u11\n  %rB_odd  = add nuw nsw i32 %u10, %u11_2\n  %rowA_h_s = select i1 %is_odd_x, i32 %rA_odd, i32 %rA_even\n  %rowB_h_s = select i1 %is_odd_x, i32 %rB_odd, i32 %rB_even\n  %rowA_h_2 = shl nuw nsw i32 %rowA_h_s, 1\n  %rowB_h_2 = shl nuw nsw i32 %rowB_h_s, 1\n  %s_even_y = add nuw nsw i32 %rowA_h_2, %rowB_h_s\n  %s_odd_y  = add nuw nsw i32 %rowA_h_s, %rowB_h_2\n  %ssum9 = select i1 %is_odd_y, i32 %s_odd_y, i32 %s_even_y\n  %srnd = add nuw nsw i32 %ssum9, 4\n  %sprod = mul nuw nsw i32 %srnd, 7282\n  %savg = lshr i32 %sprod, 16\n  %out_b = trunc i32 %savg to i8\n  %dst_ptr = getelementptr inbounds i8, ptr %dst_row, i64 %dx\n  store i8 %out_b, ptr %dst_ptr, align 1\n  %dx_next = add nuw i64 %dx, 1\n  %done_x = icmp eq i64 %dx_next, %dstW\n  br i1 %done_x, label %outer.latch, label %inner.body",
      "outer.latch:\n  %dy_next = add nuw i64 %dy, 1\n  %done_y = icmp eq i64 %dy_next, %dstH\n  br i1 %done_y, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_av1_cdef_filter_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %w, i64 noundef %h, i64 noundef %priStr64, i64 noundef %damping64) {attr} \{",
      "entry:\n  %total = mul nuw i64 %w, %h\n  %has_bytes = icmp ugt i64 %total, 0\n  br i1 %has_bytes, label %copy.init, label %exit",
      "copy.init:\n  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %total, i1 false)\n  %w_lt3 = icmp ult i64 %w, 3\n  %h_lt3 = icmp ult i64 %h, 3\n  %pri32 = trunc i64 %priStr64 to i32\n  %pri_le0 = icmp sle i32 %pri32, 0\n  %skip0 = or i1 %w_lt3, %h_lt3\n  %skip = or i1 %skip0, %pri_le0\n  br i1 %skip, label %exit, label %outer.ph",
      "outer.ph:\n  %h_limit = sub nuw i64 %h, 1\n  %w_limit = sub nuw i64 %w, 1\n  %dmp32 = trunc i64 %damping64 to i32\n  %dmp_pos = icmp ugt i32 %dmp32, 0\n  %shift_raw = select i1 %dmp_pos, i32 %dmp32, i32 1\n  %shift = and i32 %shift_raw, 31\n  %interior_w = sub nuw i64 %w, 2\n  %vec_count = and i64 %interior_w, -8\n  %vec_end = add nuw i64 1, %vec_count\n  %has_vec = icmp uge i64 %w, 10\n  %vpri_seed = insertelement <8 x i32> poison, i32 %pri32, i64 0\n  %vpri = shufflevector <8 x i32> %vpri_seed, <8 x i32> poison, <8 x i32> zeroinitializer\n  %vshift_seed = insertelement <8 x i32> poison, i32 %shift, i64 0\n  %vshift = shufflevector <8 x i32> %vshift_seed, <8 x i32> poison, <8 x i32> zeroinitializer\n  br label %outer.body",
      "outer.body:\n  %r = phi i64 [ 1, %outer.ph ], [ %r_next, %outer.latch ]\n  %r_prev = sub nuw i64 %r, 1\n  %r_next_row = add nuw i64 %r, 1\n  %row_off = mul nuw i64 %r, %w\n  %up_off  = mul nuw i64 %r_prev, %w\n  %dn_off  = mul nuw i64 %r_next_row, %w\n  %row_ptr = getelementptr inbounds i8, ptr %src, i64 %row_off\n  %up_ptr  = getelementptr inbounds i8, ptr %src, i64 %up_off\n  %dn_ptr  = getelementptr inbounds i8, ptr %src, i64 %dn_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %row_off\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %c = phi i64 [ 1, %outer.body ], [ %c_next, %vec.body ]\n  %vc_prev = sub nuw i64 %c, 1\n  %vc_plus = add nuw i64 %c, 1\n  %vp_px = getelementptr inbounds i8, ptr %row_ptr, i64 %c\n  %vp_n0 = getelementptr inbounds i8, ptr %row_ptr, i64 %vc_prev\n  %vp_n1 = getelementptr inbounds i8, ptr %row_ptr, i64 %vc_plus\n  %vp_n2 = getelementptr inbounds i8, ptr %up_ptr, i64 %c\n  %vp_n3 = getelementptr inbounds i8, ptr %dn_ptr, i64 %c\n  %vb_px = load <8 x i8>, ptr %vp_px, align 1\n  %vb_n0 = load <8 x i8>, ptr %vp_n0, align 1\n  %vb_n1 = load <8 x i8>, ptr %vp_n1, align 1\n  %vb_n2 = load <8 x i8>, ptr %vp_n2, align 1\n  %vb_n3 = load <8 x i8>, ptr %vp_n3, align 1\n  %vpx = zext <8 x i8> %vb_px to <8 x i32>\n  %vn_0 = zext <8 x i8> %vb_n0 to <8 x i32>\n  %vn_1 = zext <8 x i8> %vb_n1 to <8 x i32>\n  %vn_2 = zext <8 x i8> %vb_n2 to <8 x i32>\n  %vn_3 = zext <8 x i8> %vb_n3 to <8 x i32>\n  %vd_0 = sub nsw <8 x i32> %vn_0, %vpx\n  %vneg_0 = icmp slt <8 x i32> %vd_0, zeroinitializer\n  %vnd_0 = sub nsw <8 x i32> zeroinitializer, %vd_0\n  %vad_0 = select <8 x i1> %vneg_0, <8 x i32> %vnd_0, <8 x i32> %vd_0\n  %vsh_0 = ashr <8 x i32> %vad_0, %vshift\n  %vtm_0 = sub nsw <8 x i32> %vpri, %vsh_0\n  %vt_lt0_0 = icmp slt <8 x i32> %vtm_0, zeroinitializer\n  %vad_lt_0 = icmp slt <8 x i32> %vad_0, %vtm_0\n  %vmin_0 = select <8 x i1> %vad_lt_0, <8 x i32> %vad_0, <8 x i32> %vtm_0\n  %vmag_0 = select <8 x i1> %vt_lt0_0, <8 x i32> zeroinitializer, <8 x i32> %vmin_0\n  %vnmag_0 = sub nsw <8 x i32> zeroinitializer, %vmag_0\n  %vc_0 = select <8 x i1> %vneg_0, <8 x i32> %vnmag_0, <8 x i32> %vmag_0\n  %vd_1 = sub nsw <8 x i32> %vn_1, %vpx\n  %vneg_1 = icmp slt <8 x i32> %vd_1, zeroinitializer\n  %vnd_1 = sub nsw <8 x i32> zeroinitializer, %vd_1\n  %vad_1 = select <8 x i1> %vneg_1, <8 x i32> %vnd_1, <8 x i32> %vd_1\n  %vsh_1 = ashr <8 x i32> %vad_1, %vshift\n  %vtm_1 = sub nsw <8 x i32> %vpri, %vsh_1\n  %vt_lt0_1 = icmp slt <8 x i32> %vtm_1, zeroinitializer\n  %vad_lt_1 = icmp slt <8 x i32> %vad_1, %vtm_1\n  %vmin_1 = select <8 x i1> %vad_lt_1, <8 x i32> %vad_1, <8 x i32> %vtm_1\n  %vmag_1 = select <8 x i1> %vt_lt0_1, <8 x i32> zeroinitializer, <8 x i32> %vmin_1\n  %vnmag_1 = sub nsw <8 x i32> zeroinitializer, %vmag_1\n  %vc_1 = select <8 x i1> %vneg_1, <8 x i32> %vnmag_1, <8 x i32> %vmag_1\n  %vd_2 = sub nsw <8 x i32> %vn_2, %vpx\n  %vneg_2 = icmp slt <8 x i32> %vd_2, zeroinitializer\n  %vnd_2 = sub nsw <8 x i32> zeroinitializer, %vd_2\n  %vad_2 = select <8 x i1> %vneg_2, <8 x i32> %vnd_2, <8 x i32> %vd_2\n  %vsh_2 = ashr <8 x i32> %vad_2, %vshift\n  %vtm_2 = sub nsw <8 x i32> %vpri, %vsh_2\n  %vt_lt0_2 = icmp slt <8 x i32> %vtm_2, zeroinitializer\n  %vad_lt_2 = icmp slt <8 x i32> %vad_2, %vtm_2\n  %vmin_2 = select <8 x i1> %vad_lt_2, <8 x i32> %vad_2, <8 x i32> %vtm_2\n  %vmag_2 = select <8 x i1> %vt_lt0_2, <8 x i32> zeroinitializer, <8 x i32> %vmin_2\n  %vnmag_2 = sub nsw <8 x i32> zeroinitializer, %vmag_2\n  %vc_2 = select <8 x i1> %vneg_2, <8 x i32> %vnmag_2, <8 x i32> %vmag_2\n  %vd_3 = sub nsw <8 x i32> %vn_3, %vpx\n  %vneg_3 = icmp slt <8 x i32> %vd_3, zeroinitializer\n  %vnd_3 = sub nsw <8 x i32> zeroinitializer, %vd_3\n  %vad_3 = select <8 x i1> %vneg_3, <8 x i32> %vnd_3, <8 x i32> %vd_3\n  %vsh_3 = ashr <8 x i32> %vad_3, %vshift\n  %vtm_3 = sub nsw <8 x i32> %vpri, %vsh_3\n  %vt_lt0_3 = icmp slt <8 x i32> %vtm_3, zeroinitializer\n  %vad_lt_3 = icmp slt <8 x i32> %vad_3, %vtm_3\n  %vmin_3 = select <8 x i1> %vad_lt_3, <8 x i32> %vad_3, <8 x i32> %vtm_3\n  %vmag_3 = select <8 x i1> %vt_lt0_3, <8 x i32> zeroinitializer, <8 x i32> %vmin_3\n  %vnmag_3 = sub nsw <8 x i32> zeroinitializer, %vmag_3\n  %vc_3 = select <8 x i1> %vneg_3, <8 x i32> %vnmag_3, <8 x i32> %vmag_3\n  %vs01 = add nsw <8 x i32> %vc_0, %vc_1\n  %vs23 = add nsw <8 x i32> %vc_2, %vc_3\n  %vsum = add nsw <8 x i32> %vs01, %vs23\n  %vsrnd = add nsw <8 x i32> %vsum, <i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2>\n  %vsdiv = ashr <8 x i32> %vsrnd, <i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2>\n  %vout_raw = add nsw <8 x i32> %vpx, %vsdiv\n  %vlt0 = icmp slt <8 x i32> %vout_raw, zeroinitializer\n  %vgt255 = icmp sgt <8 x i32> %vout_raw, <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>\n  %vcl0 = select <8 x i1> %vlt0, <8 x i32> zeroinitializer, <8 x i32> %vout_raw\n  %vcl = select <8 x i1> %vgt255, <8 x i32> <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>, <8 x i32> %vcl0\n  %vout_b = trunc <8 x i32> %vcl to <8 x i8>\n  %vdst_p = getelementptr inbounds i8, ptr %dst_row, i64 %c\n  store <8 x i8> %vout_b, ptr %vdst_p, align 1\n  %c_next = add nuw i64 %c, 8\n  %vec_done = icmp eq i64 %c_next, %vec_end\n  br i1 %vec_done, label %scalar.check, label %vec.body",
      "scalar.check:\n  %dx_start = phi i64 [ 1, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %w_limit\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %sc = phi i64 [ %dx_start, %scalar.check ], [ %sc_next, %inner.body ]\n  %c_prev = sub nuw i64 %sc, 1\n  %c_plus = add nuw i64 %sc, 1\n  %p_px = getelementptr inbounds i8, ptr %row_ptr, i64 %sc\n  %p_n0 = getelementptr inbounds i8, ptr %row_ptr, i64 %c_prev\n  %p_n1 = getelementptr inbounds i8, ptr %row_ptr, i64 %c_plus\n  %p_n2 = getelementptr inbounds i8, ptr %up_ptr, i64 %sc\n  %p_n3 = getelementptr inbounds i8, ptr %dn_ptr, i64 %sc\n  %b_px = load i8, ptr %p_px, align 1\n  %b_n0 = load i8, ptr %p_n0, align 1\n  %b_n1 = load i8, ptr %p_n1, align 1\n  %b_n2 = load i8, ptr %p_n2, align 1\n  %b_n3 = load i8, ptr %p_n3, align 1\n  %px = zext i8 %b_px to i32\n  %n0 = zext i8 %b_n0 to i32\n  %n1 = zext i8 %b_n1 to i32\n  %n2 = zext i8 %b_n2 to i32\n  %n3 = zext i8 %b_n3 to i32\n  %d0 = sub nsw i32 %n0, %px\n  %neg0 = icmp slt i32 %d0, 0\n  %nd0 = sub nsw i32 0, %d0\n  %ad0 = select i1 %neg0, i32 %nd0, i32 %d0\n  %sh0 = ashr i32 %ad0, %shift\n  %tm0 = sub nsw i32 %pri32, %sh0\n  %t0_lt0 = icmp slt i32 %tm0, 0\n  %ad0_lt = icmp slt i32 %ad0, %tm0\n  %min0 = select i1 %ad0_lt, i32 %ad0, i32 %tm0\n  %mag0 = select i1 %t0_lt0, i32 0, i32 %min0\n  %nmag0 = sub nsw i32 0, %mag0\n  %c0 = select i1 %neg0, i32 %nmag0, i32 %mag0\n  %d1 = sub nsw i32 %n1, %px\n  %neg1 = icmp slt i32 %d1, 0\n  %nd1 = sub nsw i32 0, %d1\n  %ad1 = select i1 %neg1, i32 %nd1, i32 %d1\n  %sh1 = ashr i32 %ad1, %shift\n  %tm1 = sub nsw i32 %pri32, %sh1\n  %t1_lt0 = icmp slt i32 %tm1, 0\n  %ad1_lt = icmp slt i32 %ad1, %tm1\n  %min1 = select i1 %ad1_lt, i32 %ad1, i32 %tm1\n  %mag1 = select i1 %t1_lt0, i32 0, i32 %min1\n  %nmag1 = sub nsw i32 0, %mag1\n  %c1 = select i1 %neg1, i32 %nmag1, i32 %mag1\n  %d2 = sub nsw i32 %n2, %px\n  %neg2 = icmp slt i32 %d2, 0\n  %nd2 = sub nsw i32 0, %d2\n  %ad2 = select i1 %neg2, i32 %nd2, i32 %d2\n  %sh2 = ashr i32 %ad2, %shift\n  %tm2 = sub nsw i32 %pri32, %sh2\n  %t2_lt0 = icmp slt i32 %tm2, 0\n  %ad2_lt = icmp slt i32 %ad2, %tm2\n  %min2 = select i1 %ad2_lt, i32 %ad2, i32 %tm2\n  %mag2 = select i1 %t2_lt0, i32 0, i32 %min2\n  %nmag2 = sub nsw i32 0, %mag2\n  %c2 = select i1 %neg2, i32 %nmag2, i32 %mag2\n  %d3 = sub nsw i32 %n3, %px\n  %neg3 = icmp slt i32 %d3, 0\n  %nd3 = sub nsw i32 0, %d3\n  %ad3 = select i1 %neg3, i32 %nd3, i32 %d3\n  %sh3 = ashr i32 %ad3, %shift\n  %tm3 = sub nsw i32 %pri32, %sh3\n  %t3_lt0 = icmp slt i32 %tm3, 0\n  %ad3_lt = icmp slt i32 %ad3, %tm3\n  %min3 = select i1 %ad3_lt, i32 %ad3, i32 %tm3\n  %mag3 = select i1 %t3_lt0, i32 0, i32 %min3\n  %nmag3 = sub nsw i32 0, %mag3\n  %c3 = select i1 %neg3, i32 %nmag3, i32 %mag3\n  %s01 = add nsw i32 %c0, %c1\n  %s23 = add nsw i32 %c2, %c3\n  %sum = add nsw i32 %s01, %s23\n  %srnd = add nsw i32 %sum, 2\n  %sdiv = ashr i32 %srnd, 2\n  %out_raw = add nsw i32 %px, %sdiv\n  %lt0 = icmp slt i32 %out_raw, 0\n  %gt255 = icmp sgt i32 %out_raw, 255\n  %cl0 = select i1 %lt0, i32 0, i32 %out_raw\n  %cl = select i1 %gt255, i32 255, i32 %cl0\n  %out_b = trunc i32 %cl to i8\n  %dst_p = getelementptr inbounds i8, ptr %dst_row, i64 %sc\n  store i8 %out_b, ptr %dst_p, align 1\n  %sc_next = add nuw nsw i64 %sc, 1\n  %done_c = icmp eq i64 %sc_next, %w_limit\n  br i1 %done_c, label %outer.latch, label %inner.body" ++ loopMd,
      "outer.latch:\n  %r_next = add nuw nsw i64 %r, 1\n  %done_r = icmp eq i64 %r_next, %h_limit\n  br i1 %done_r, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_stencil2d_box3x3_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %w, i64 noundef %h) {attr} \{",
      "entry:\n  %total = mul nuw i64 %w, %h\n  %has_bytes = icmp ugt i64 %total, 0\n  br i1 %has_bytes, label %copy.init, label %exit",
      "copy.init:\n  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %total, i1 false)\n  %w_lt3 = icmp ult i64 %w, 3\n  %h_lt3 = icmp ult i64 %h, 3\n  %skip = or i1 %w_lt3, %h_lt3\n  br i1 %skip, label %exit, label %outer.ph",
      "outer.ph:\n  %h_limit = sub nuw i64 %h, 1\n  %w_limit = sub nuw i64 %w, 1\n  %interior_w = sub nuw i64 %w, 2\n  %vec_count = and i64 %interior_w, -8\n  %vec_end = add nuw i64 1, %vec_count\n  %has_vec = icmp uge i64 %w, 10\n  br label %outer.body",
      "outer.body:\n  %r = phi i64 [ 1, %outer.ph ], [ %r_next, %outer.latch ]\n  %r_prev = sub nuw i64 %r, 1\n  %r_next_row = add nuw i64 %r, 1\n  %up_off  = mul nuw i64 %r_prev, %w\n  %row_off = mul nuw i64 %r, %w\n  %dn_off  = mul nuw i64 %r_next_row, %w\n  %up_ptr  = getelementptr inbounds i8, ptr %src, i64 %up_off\n  %row_ptr = getelementptr inbounds i8, ptr %src, i64 %row_off\n  %dn_ptr  = getelementptr inbounds i8, ptr %src, i64 %dn_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %row_off\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %c = phi i64 [ 1, %outer.body ], [ %c_next, %vec.body ]\n  %vc_prev = sub nuw i64 %c, 1\n  %vc_plus = add nuw i64 %c, 1\n  %vp00 = getelementptr inbounds i8, ptr %up_ptr, i64 %vc_prev\n  %vb00 = load <8 x i8>, ptr %vp00, align 1\n  %vu00 = zext <8 x i8> %vb00 to <8 x i16>\n  %vp01 = getelementptr inbounds i8, ptr %up_ptr, i64 %c\n  %vb01 = load <8 x i8>, ptr %vp01, align 1\n  %vu01 = zext <8 x i8> %vb01 to <8 x i16>\n  %vp02 = getelementptr inbounds i8, ptr %up_ptr, i64 %vc_plus\n  %vb02 = load <8 x i8>, ptr %vp02, align 1\n  %vu02 = zext <8 x i8> %vb02 to <8 x i16>\n  %vp10 = getelementptr inbounds i8, ptr %row_ptr, i64 %vc_prev\n  %vb10 = load <8 x i8>, ptr %vp10, align 1\n  %vu10 = zext <8 x i8> %vb10 to <8 x i16>\n  %vp11 = getelementptr inbounds i8, ptr %row_ptr, i64 %c\n  %vb11 = load <8 x i8>, ptr %vp11, align 1\n  %vu11 = zext <8 x i8> %vb11 to <8 x i16>\n  %vp12 = getelementptr inbounds i8, ptr %row_ptr, i64 %vc_plus\n  %vb12 = load <8 x i8>, ptr %vp12, align 1\n  %vu12 = zext <8 x i8> %vb12 to <8 x i16>\n  %vp20 = getelementptr inbounds i8, ptr %dn_ptr, i64 %vc_prev\n  %vb20 = load <8 x i8>, ptr %vp20, align 1\n  %vu20 = zext <8 x i8> %vb20 to <8 x i16>\n  %vp21 = getelementptr inbounds i8, ptr %dn_ptr, i64 %c\n  %vb21 = load <8 x i8>, ptr %vp21, align 1\n  %vu21 = zext <8 x i8> %vb21 to <8 x i16>\n  %vp22 = getelementptr inbounds i8, ptr %dn_ptr, i64 %vc_plus\n  %vb22 = load <8 x i8>, ptr %vp22, align 1\n  %vu22 = zext <8 x i8> %vb22 to <8 x i16>\n  %vsum2 = add nuw nsw <8 x i16> %vu00, %vu01\n  %vsum3 = add nuw nsw <8 x i16> %vsum2, %vu02\n  %vsum4 = add nuw nsw <8 x i16> %vsum3, %vu10\n  %vsum5 = add nuw nsw <8 x i16> %vsum4, %vu11\n  %vsum6 = add nuw nsw <8 x i16> %vsum5, %vu12\n  %vsum7 = add nuw nsw <8 x i16> %vsum6, %vu20\n  %vsum8 = add nuw nsw <8 x i16> %vsum7, %vu21\n  %vsum9 = add nuw nsw <8 x i16> %vsum8, %vu22\n  %vsum32 = zext <8 x i16> %vsum9 to <8 x i32>\n  %vrnd = add nuw nsw <8 x i32> %vsum32, <i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4>\n  %vprod = mul nuw nsw <8 x i32> %vrnd, <i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282>\n  %vavg = lshr <8 x i32> %vprod, <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>\n  %vout = trunc <8 x i32> %vavg to <8 x i8>\n  %vdst = getelementptr inbounds i8, ptr %dst_row, i64 %c\n  store <8 x i8> %vout, ptr %vdst, align 1\n  %c_next = add nuw i64 %c, 8\n  %vec_done = icmp eq i64 %c_next, %vec_end\n  br i1 %vec_done, label %scalar.check, label %vec.body",
      "scalar.check:\n  %dx_start = phi i64 [ 1, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %w_limit\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %sc = phi i64 [ %dx_start, %scalar.check ], [ %sc_next, %inner.body ]\n  %c_prev = sub nuw i64 %sc, 1\n  %c_plus = add nuw i64 %sc, 1\n  %p00 = getelementptr inbounds i8, ptr %up_ptr, i64 %c_prev\n  %p01 = getelementptr inbounds i8, ptr %up_ptr, i64 %sc\n  %p02 = getelementptr inbounds i8, ptr %up_ptr, i64 %c_plus\n  %p10 = getelementptr inbounds i8, ptr %row_ptr, i64 %c_prev\n  %p11 = getelementptr inbounds i8, ptr %row_ptr, i64 %sc\n  %p12 = getelementptr inbounds i8, ptr %row_ptr, i64 %c_plus\n  %p20 = getelementptr inbounds i8, ptr %dn_ptr, i64 %c_prev\n  %p21 = getelementptr inbounds i8, ptr %dn_ptr, i64 %sc\n  %p22 = getelementptr inbounds i8, ptr %dn_ptr, i64 %c_plus\n  %b00 = load i8, ptr %p00, align 1\n  %b01 = load i8, ptr %p01, align 1\n  %b02 = load i8, ptr %p02, align 1\n  %b10 = load i8, ptr %p10, align 1\n  %b11 = load i8, ptr %p11, align 1\n  %b12 = load i8, ptr %p12, align 1\n  %b20 = load i8, ptr %p20, align 1\n  %b21 = load i8, ptr %p21, align 1\n  %b22 = load i8, ptr %p22, align 1\n  %u00 = zext i8 %b00 to i32\n  %u01 = zext i8 %b01 to i32\n  %u02 = zext i8 %b02 to i32\n  %u10 = zext i8 %b10 to i32\n  %u11 = zext i8 %b11 to i32\n  %u12 = zext i8 %b12 to i32\n  %u20 = zext i8 %b20 to i32\n  %u21 = zext i8 %b21 to i32\n  %u22 = zext i8 %b22 to i32\n  %s0 = add nuw nsw i32 %u00, %u01\n  %s1 = add nuw nsw i32 %s0, %u02\n  %s2 = add nuw nsw i32 %s1, %u10\n  %s3 = add nuw nsw i32 %s2, %u11\n  %s4 = add nuw nsw i32 %s3, %u12\n  %s5 = add nuw nsw i32 %s4, %u20\n  %s6 = add nuw nsw i32 %s5, %u21\n  %sum9 = add nuw nsw i32 %s6, %u22\n  %rnd = add nuw nsw i32 %sum9, 4\n  %prod = mul nuw nsw i32 %rnd, 7282\n  %avg = lshr i32 %prod, 16\n  %out_b = trunc i32 %avg to i8\n  %dst_p = getelementptr inbounds i8, ptr %dst_row, i64 %sc\n  store i8 %out_b, ptr %dst_p, align 1\n  %sc_next = add nuw nsw i64 %sc, 1\n  %done_c = icmp eq i64 %sc_next, %w_limit\n  br i1 %done_c, label %outer.latch, label %inner.body" ++ loopMd,
      "outer.latch:\n  %r_next = add nuw nsw i64 %r, 1\n  %done_r = icmp eq i64 %r_next, %h_limit\n  br i1 %done_r, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    mkLumaStatsFn false,
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_swscale_bilinear_q8_u8(ptr noalias noundef %dst, ptr noalias noundef readonly %src, i64 noundef %srcW, i64 noundef %srcH, i64 noundef %srcStride, i64 noundef %dstW, i64 noundef %dstH) {attr} \{",
      "entry:\n  %sx0_tab = alloca [4096 x i64], align 16\n  %sx1_tab = alloca [4096 x i64], align 16\n  %fx_tab = alloca [4096 x i32], align 16\n  %sw0 = icmp eq i64 %srcW, 0\n  %sh0 = icmp eq i64 %srcH, 0\n  %dw0 = icmp eq i64 %dstW, 0\n  %dh0 = icmp eq i64 %dstH, 0\n  %s0 = or i1 %sw0, %sh0\n  %d0 = or i1 %dw0, %dh0\n  %empty = or i1 %s0, %d0\n  %lastX = sub i64 %srcW, 1\n  %lastY = sub i64 %srcH, 1\n  %scaleX = shl i64 %srcW, 8\n  %scaleY = shl i64 %srcH, 8\n  %use_tab = icmp ule i64 %dstW, 4096\n  br i1 %empty, label %exit, label %check.tab",
      mkQ8Body false,
      "exit:\n  ret void\n}"
    ],
    "declare i32 @llvm.vector.reduce.add.v16i32(<16 x i32>)",
    "declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>)",
    mkLumaAcceptance16x16Fn false,
    mkLumaAcceptance16x16Fn true
  ] ++ ["declare <4 x i32> @llvm.umin.v4i32(<4 x i32>, <4 x i32>)", mkLumaStatsFn true, String.intercalate "\n" [
      "define weak_odr dso_local void @lean_native_swscale_bilinear_q8_u16le(ptr %src, ptr %dst, i64 %sw, i64 %sh, i64 %dw, i64 %dh) " ++ attr ++ " {",
      "entry:\n  %sw0 = icmp eq i64 %sw, 0\n  %sh0 = icmp eq i64 %sh, 0\n  %dw0 = icmp eq i64 %dw, 0\n  %dh0 = icmp eq i64 %dh, 0\n  %s0 = or i1 %sw0, %sh0\n  %d0 = or i1 %dw0, %dh0\n  %empty = or i1 %s0, %d0\n  br i1 %empty, label %exit, label %identity",
      "identity:\n  %samew = icmp eq i64 %sw, %dw\n  %sameh = icmp eq i64 %sh, %dh\n  %same = and i1 %samew, %sameh\n  br i1 %same, label %copy, label %dispatch",
      "copy:\n  %pixels = mul i64 %sw, %sh\n  %bytes = shl i64 %pixels, 1\n  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %bytes, i1 false)\n  br label %exit",
      "dispatch:\n  %w2 = mul i64 %dw, 2\n  %h2 = mul i64 %dh, 2\n  %w3 = mul i64 %dw, 3\n  %h3 = mul i64 %dh, 3\n  %eqw2 = icmp eq i64 %sw, %w2\n  %eqh2 = icmp eq i64 %sh, %h2\n  %eq2 = and i1 %eqw2, %eqh2\n  %eqw3 = icmp eq i64 %sw, %w3\n  %eqh3 = icmp eq i64 %sh, %h3\n  %eq3 = and i1 %eqw3, %eqh3\n  %vlim = and i64 %dw, -4\n  br i1 %eq2, label %b2row, label %check3",
      "check3:\n  br i1 %eq3, label %b3row, label %check3to2",
      "b2row:\n  %y2 = phi i64 [ 0, %dispatch ], [ %yn2, %b2end ]\n  %r2a = mul i64 %y2, %sw\n  %r2 = shl i64 %r2a, 1\n  %dr2 = mul i64 %y2, %dw\n  br label %b2veccond",
      "b2veccond:\n  %x2v = phi i64 [ 0, %b2row ], [ %x2vn, %b2vec ]\n  %more2v = icmp ult i64 %x2v, %vlim\n  br i1 %more2v, label %b2vec, label %b2cond",
      "b2vec:\n  %sx2v = shl i64 %x2v, 1\n  %i2v = add i64 %r2, %sx2v\n  %j2v = add i64 %i2v, %sw\n  %p2v = getelementptr i16, ptr %src, i64 %i2v\n  %q2v = getelementptr i16, ptr %src, i64 %j2v\n  %a2v = load <8 x i16>, ptr %p2v, align 1\n  %b2v = load <8 x i16>, ptr %q2v, align 1\n  %a2wide = zext <8 x i16> %a2v to <8 x i32>\n  %b2wide = zext <8 x i16> %b2v to <8 x i32>\n  %a0 = shufflevector <8 x i32> %a2wide, <8 x i32> poison, <4 x i32> <i32 0, i32 2, i32 4, i32 6>\n  %a1 = shufflevector <8 x i32> %a2wide, <8 x i32> poison, <4 x i32> <i32 1, i32 3, i32 5, i32 7>\n  %b0 = shufflevector <8 x i32> %b2wide, <8 x i32> poison, <4 x i32> <i32 0, i32 2, i32 4, i32 6>\n  %b1 = shufflevector <8 x i32> %b2wide, <8 x i32> poison, <4 x i32> <i32 1, i32 3, i32 5, i32 7>\n  %va = add <4 x i32> %a0, %a1\n  %vb = add <4 x i32> %b0, %b1\n  %vs = add <4 x i32> %va, %vb\n  %vr = add <4 x i32> %vs, <i32 2, i32 2, i32 2, i32 2>\n  %vo = lshr <4 x i32> %vr, <i32 2, i32 2, i32 2, i32 2>\n  %vt = trunc <4 x i32> %vo to <4 x i16>\n  %di2v = add i64 %dr2, %x2v\n  %dp2v = getelementptr i16, ptr %dst, i64 %di2v\n  store <4 x i16> %vt, ptr %dp2v, align 1\n  %x2vn = add i64 %x2v, 4\n  br label %b2veccond",
      "b2cond:\n  %x2 = phi i64 [ %x2v, %b2veccond ], [ %xn2, %b2body ]\n  %more2 = icmp ult i64 %x2, %dw\n  br i1 %more2, label %b2body, label %b2end",
      "b2body:\n  %sx2 = shl i64 %x2, 1\n  %base2 = add i64 %r2, %sx2\n%row2_0 = mul i64 %sw, 0\n%base2_0 = add i64 %base2, %row2_0\n%i2_0_0 = add i64 %base2_0, 0\n  %p2_0_0 = getelementptr i16, ptr %src, i64 %i2_0_0\n  %b2_0_0 = load i16, ptr %p2_0_0, align 1\n  %v2_0_0 = zext i16 %b2_0_0 to i32\n%i2_0_1 = add i64 %base2_0, 1\n  %p2_0_1 = getelementptr i16, ptr %src, i64 %i2_0_1\n  %b2_0_1 = load i16, ptr %p2_0_1, align 1\n  %v2_0_1 = zext i16 %b2_0_1 to i32\n%row2_1 = mul i64 %sw, 1\n%base2_1 = add i64 %base2, %row2_1\n%i2_1_0 = add i64 %base2_1, 0\n  %p2_1_0 = getelementptr i16, ptr %src, i64 %i2_1_0\n  %b2_1_0 = load i16, ptr %p2_1_0, align 1\n  %v2_1_0 = zext i16 %b2_1_0 to i32\n%i2_1_1 = add i64 %base2_1, 1\n  %p2_1_1 = getelementptr i16, ptr %src, i64 %i2_1_1\n  %b2_1_1 = load i16, ptr %p2_1_1, align 1\n  %v2_1_1 = zext i16 %b2_1_1 to i32\n%sum2_0 = add i32 %v2_0_0, %v2_0_1\n%sum2_1 = add i32 %sum2_0, %v2_1_0\n%sum2_2 = add i32 %sum2_1, %v2_1_1\n%round2 = add i32 %sum2_2, 2\n%out2 = lshr i32 %round2, 2\n  %tr2 = trunc i32 %out2 to i16\n%di2 = add i64 %dr2, %x2\n  %dp2 = getelementptr i16, ptr %dst, i64 %di2\n  store i16 %tr2, ptr %dp2, align 1\n  %xn2 = add i64 %x2, 1\nbr label %b2cond",
      "b2end:\n  %yn2 = add i64 %y2, 1\n  %ymore2 = icmp ult i64 %yn2, %dh\n  br i1 %ymore2, label %b2row, label %exit",
      "b3row:\n  %y3 = phi i64 [ 0, %check3 ], [ %yn3, %b3end ]\n  %r3a = mul i64 %y3, %sw\n  %r3 = mul i64 %r3a, 3\n  %dr3 = mul i64 %y3, %dw\n  br label %b3veccond",
      "b3veccond:\n  %x3v = phi i64 [ 0, %b3row ], [ %x3vn, %b3vec ]\n  %more3v = icmp ult i64 %x3v, %vlim\n  br i1 %more3v, label %b3vec, label %b3cond",
      "b3vec:\n  %sx3v = mul i64 %x3v, 3\n  %base3v = add i64 %r3, %sx3v\n  %row3v0 = mul i64 %sw, 0\n  %i3v0 = add i64 %base3v, %row3v0\n  %p3v0 = getelementptr i16, ptr %src, i64 %i3v0\n  %q3v0 = getelementptr i16, ptr %p3v0, i64 8\n  %lo3v0 = load <8 x i16>, ptr %p3v0, align 1\n  %hi3v0 = load <4 x i16>, ptr %q3v0, align 1\n  %lw3v0 = zext <8 x i16> %lo3v0 to <8 x i32>\n  %hw3v0 = zext <4 x i16> %hi3v0 to <4 x i32>\n  %hp3v0 = shufflevector <4 x i32> %hw3v0, <4 x i32> poison, <8 x i32> <i32 0, i32 1, i32 2, i32 3, i32 poison, i32 poison, i32 poison, i32 poison>\n  %c3v00 = shufflevector <8 x i32> %lw3v0, <8 x i32> %hp3v0, <4 x i32> <i32 0, i32 3, i32 6, i32 9>\n  %c3v01 = shufflevector <8 x i32> %lw3v0, <8 x i32> %hp3v0, <4 x i32> <i32 1, i32 4, i32 7, i32 10>\n  %c3v02 = shufflevector <8 x i32> %lw3v0, <8 x i32> %hp3v0, <4 x i32> <i32 2, i32 5, i32 8, i32 11>\n  %row3v1 = mul i64 %sw, 1\n  %i3v1 = add i64 %base3v, %row3v1\n  %p3v1 = getelementptr i16, ptr %src, i64 %i3v1\n  %q3v1 = getelementptr i16, ptr %p3v1, i64 8\n  %lo3v1 = load <8 x i16>, ptr %p3v1, align 1\n  %hi3v1 = load <4 x i16>, ptr %q3v1, align 1\n  %lw3v1 = zext <8 x i16> %lo3v1 to <8 x i32>\n  %hw3v1 = zext <4 x i16> %hi3v1 to <4 x i32>\n  %hp3v1 = shufflevector <4 x i32> %hw3v1, <4 x i32> poison, <8 x i32> <i32 0, i32 1, i32 2, i32 3, i32 poison, i32 poison, i32 poison, i32 poison>\n  %c3v10 = shufflevector <8 x i32> %lw3v1, <8 x i32> %hp3v1, <4 x i32> <i32 0, i32 3, i32 6, i32 9>\n  %c3v11 = shufflevector <8 x i32> %lw3v1, <8 x i32> %hp3v1, <4 x i32> <i32 1, i32 4, i32 7, i32 10>\n  %c3v12 = shufflevector <8 x i32> %lw3v1, <8 x i32> %hp3v1, <4 x i32> <i32 2, i32 5, i32 8, i32 11>\n  %row3v2 = mul i64 %sw, 2\n  %i3v2 = add i64 %base3v, %row3v2\n  %p3v2 = getelementptr i16, ptr %src, i64 %i3v2\n  %q3v2 = getelementptr i16, ptr %p3v2, i64 8\n  %lo3v2 = load <8 x i16>, ptr %p3v2, align 1\n  %hi3v2 = load <4 x i16>, ptr %q3v2, align 1\n  %lw3v2 = zext <8 x i16> %lo3v2 to <8 x i32>\n  %hw3v2 = zext <4 x i16> %hi3v2 to <4 x i32>\n  %hp3v2 = shufflevector <4 x i32> %hw3v2, <4 x i32> poison, <8 x i32> <i32 0, i32 1, i32 2, i32 3, i32 poison, i32 poison, i32 poison, i32 poison>\n  %c3v20 = shufflevector <8 x i32> %lw3v2, <8 x i32> %hp3v2, <4 x i32> <i32 0, i32 3, i32 6, i32 9>\n  %c3v21 = shufflevector <8 x i32> %lw3v2, <8 x i32> %hp3v2, <4 x i32> <i32 1, i32 4, i32 7, i32 10>\n  %c3v22 = shufflevector <8 x i32> %lw3v2, <8 x i32> %hp3v2, <4 x i32> <i32 2, i32 5, i32 8, i32 11>\n  %s3v1 = add <4 x i32> %c3v00, %c3v01\n  %s3v2 = add <4 x i32> %s3v1, %c3v02\n  %s3v3 = add <4 x i32> %s3v2, %c3v10\n  %s3v4 = add <4 x i32> %s3v3, %c3v11\n  %s3v5 = add <4 x i32> %s3v4, %c3v12\n  %s3v6 = add <4 x i32> %s3v5, %c3v20\n  %s3v7 = add <4 x i32> %s3v6, %c3v21\n  %s3v8 = add <4 x i32> %s3v7, %c3v22\n  %vr3 = add <4 x i32> %s3v8, <i32 4, i32 4, i32 4, i32 4>\n  %vo3 = udiv <4 x i32> %vr3, <i32 9, i32 9, i32 9, i32 9>\n  %vt3 = trunc <4 x i32> %vo3 to <4 x i16>\n  %di3v = add i64 %dr3, %x3v\n  %dp3v = getelementptr i16, ptr %dst, i64 %di3v\n  store <4 x i16> %vt3, ptr %dp3v, align 1\n  %x3vn = add i64 %x3v, 4\n  br label %b3veccond",
      "b3cond:\n  %x3 = phi i64 [ %x3v, %b3veccond ], [ %xn3, %b3body ]\n  %more3 = icmp ult i64 %x3, %dw\n  br i1 %more3, label %b3body, label %b3end",
      "b3body:\n  %sx3 = mul i64 %x3, 3\n  %base3 = add i64 %r3, %sx3\n%row3_0 = mul i64 %sw, 0\n%base3_0 = add i64 %base3, %row3_0\n%i3_0_0 = add i64 %base3_0, 0\n  %p3_0_0 = getelementptr i16, ptr %src, i64 %i3_0_0\n  %b3_0_0 = load i16, ptr %p3_0_0, align 1\n  %v3_0_0 = zext i16 %b3_0_0 to i32\n%i3_0_1 = add i64 %base3_0, 1\n  %p3_0_1 = getelementptr i16, ptr %src, i64 %i3_0_1\n  %b3_0_1 = load i16, ptr %p3_0_1, align 1\n  %v3_0_1 = zext i16 %b3_0_1 to i32\n%i3_0_2 = add i64 %base3_0, 2\n  %p3_0_2 = getelementptr i16, ptr %src, i64 %i3_0_2\n  %b3_0_2 = load i16, ptr %p3_0_2, align 1\n  %v3_0_2 = zext i16 %b3_0_2 to i32\n%row3_1 = mul i64 %sw, 1\n%base3_1 = add i64 %base3, %row3_1\n%i3_1_0 = add i64 %base3_1, 0\n  %p3_1_0 = getelementptr i16, ptr %src, i64 %i3_1_0\n  %b3_1_0 = load i16, ptr %p3_1_0, align 1\n  %v3_1_0 = zext i16 %b3_1_0 to i32\n%i3_1_1 = add i64 %base3_1, 1\n  %p3_1_1 = getelementptr i16, ptr %src, i64 %i3_1_1\n  %b3_1_1 = load i16, ptr %p3_1_1, align 1\n  %v3_1_1 = zext i16 %b3_1_1 to i32\n%i3_1_2 = add i64 %base3_1, 2\n  %p3_1_2 = getelementptr i16, ptr %src, i64 %i3_1_2\n  %b3_1_2 = load i16, ptr %p3_1_2, align 1\n  %v3_1_2 = zext i16 %b3_1_2 to i32\n%row3_2 = mul i64 %sw, 2\n%base3_2 = add i64 %base3, %row3_2\n%i3_2_0 = add i64 %base3_2, 0\n  %p3_2_0 = getelementptr i16, ptr %src, i64 %i3_2_0\n  %b3_2_0 = load i16, ptr %p3_2_0, align 1\n  %v3_2_0 = zext i16 %b3_2_0 to i32\n%i3_2_1 = add i64 %base3_2, 1\n  %p3_2_1 = getelementptr i16, ptr %src, i64 %i3_2_1\n  %b3_2_1 = load i16, ptr %p3_2_1, align 1\n  %v3_2_1 = zext i16 %b3_2_1 to i32\n%i3_2_2 = add i64 %base3_2, 2\n  %p3_2_2 = getelementptr i16, ptr %src, i64 %i3_2_2\n  %b3_2_2 = load i16, ptr %p3_2_2, align 1\n  %v3_2_2 = zext i16 %b3_2_2 to i32\n%sum3_0 = add i32 %v3_0_0, %v3_0_1\n%sum3_1 = add i32 %sum3_0, %v3_0_2\n%sum3_2 = add i32 %sum3_1, %v3_1_0\n%sum3_3 = add i32 %sum3_2, %v3_1_1\n%sum3_4 = add i32 %sum3_3, %v3_1_2\n%sum3_5 = add i32 %sum3_4, %v3_2_0\n%sum3_6 = add i32 %sum3_5, %v3_2_1\n%sum3_7 = add i32 %sum3_6, %v3_2_2\n%round3 = add i32 %sum3_7, 4\n  %out3 = udiv i32 %round3, 9\n  %tr3 = trunc i32 %out3 to i16\n%di3 = add i64 %dr3, %x3\n  %dp3 = getelementptr i16, ptr %dst, i64 %di3\n  store i16 %tr3, ptr %dp3, align 1\n  %xn3 = add i64 %x3, 1\n  br label %b3cond",
      "b3end:\n  %yn3 = add i64 %y3, 1\n  %ymore3 = icmp ult i64 %yn3, %dh\n  br i1 %ymore3, label %b3row, label %exit",
      "check3to2:\n  %sw_wide = zext i64 %sw to i128\n  %sh_wide = zext i64 %sh to i128\n  %dw_wide = zext i64 %dw to i128\n  %dh_wide = zext i64 %dh to i128\n  %sw2 = shl i128 %sw_wide, 1\n  %sh2 = shl i128 %sh_wide, 1\n  %dw3 = mul i128 %dw_wide, 3\n  %dh3 = mul i128 %dh_wide, 3\n  %ratio_w = icmp eq i128 %sw2, %dw3\n  %ratio_h = icmp eq i128 %sh2, %dh3\n  %min_w = icmp uge i64 %sw, 3\n  %min_h = icmp uge i64 %sh, 3\n  %ratio = and i1 %ratio_w, %ratio_h\n  %min_dims = and i1 %min_w, %min_h\n  %is3to2 = and i1 %ratio, %min_dims\n  br i1 %is3to2, label %b3to2row, label %qsetup\nb3to2row:\n  %bdy = phi i64 [ 0, %check3to2 ], [ %bnextY, %browEnd ]\n  %byhalf = lshr i64 %bdy, 1\n  %bsy0 = add i64 %bdy, %byhalf\n  %byp = and i64 %bdy, 1\n  %bsy1 = add i64 %bsy0, %byp\n  %br0 = mul i64 %bsy0, %sw\n  %br1 = mul i64 %bsy1, %sw\n  %bdr = mul i64 %bdy, %dw\n  br label %bveccond\nbveccond:\n  %bx = phi i64 [ 0, %b3to2row ], [ %bxnext, %bvec ]\n  %bsx = phi i64 [ 0, %b3to2row ], [ %bsxnext, %bvec ]\n  %bmore = icmp ult i64 %bx, %vlim\n  br i1 %bmore, label %bvec, label %btailcheck\nbvec:\n  %bvi0 = add i64 %br0, %bsx\n  %bvp0 = getelementptr i16, ptr %src, i64 %bvi0\n  %bva0 = load <6 x i16>, ptr %bvp0, align 1\n  %bvz0 = zext <6 x i16> %bva0 to <6 x i32>\n  %bvi1 = add i64 %br1, %bsx\n  %bvp1 = getelementptr i16, ptr %src, i64 %bvi1\n  %bva1 = load <6 x i16>, ptr %bvp1, align 1\n  %bvz1 = zext <6 x i16> %bva1 to <6 x i32>\n  %bvs = add <6 x i32> %bvz0, %bvz1\n  %bvc0 = shufflevector <6 x i32> %bvs, <6 x i32> poison, <4 x i32> <i32 0, i32 1, i32 3, i32 4>\n  %bvc1 = shufflevector <6 x i32> %bvs, <6 x i32> poison, <4 x i32> <i32 0, i32 2, i32 3, i32 5>\n  %bvsum = add <4 x i32> %bvc0, %bvc1\n  %bvrnd = add <4 x i32> %bvsum, <i32 2, i32 2, i32 2, i32 2>\n  %bvavg = lshr <4 x i32> %bvrnd, <i32 2, i32 2, i32 2, i32 2>\n  %bvover = icmp ugt <4 x i32> %bvavg, <i32 1023, i32 1023, i32 1023, i32 1023>\n  %bvclip = select <4 x i1> %bvover, <4 x i32> <i32 1023, i32 1023, i32 1023, i32 1023>, <4 x i32> %bvavg\n  %bvout = trunc <4 x i32> %bvclip to <4 x i16>\n  %bvdi = add i64 %bdr, %bx\n  %bvdp = getelementptr i16, ptr %dst, i64 %bvdi\n  store <4 x i16> %bvout, ptr %bvdp, align 1\n  %bxnext = add i64 %bx, 4\n  %bsxnext = add i64 %bsx, 6\n  br label %bveccond\nbtailcheck:\n  %btail = icmp ult i64 %bx, %dw\n  br i1 %btail, label %bpair, label %browEnd\nbpair:\n  %bpi0 = add i64 %br0, %bsx\n  %bpp0 = getelementptr i16, ptr %src, i64 %bpi0\n  %bpa0 = load <3 x i16>, ptr %bpp0, align 1\n  %bpz0 = zext <3 x i16> %bpa0 to <3 x i32>\n  %bpi1 = add i64 %br1, %bsx\n  %bpp1 = getelementptr i16, ptr %src, i64 %bpi1\n  %bpa1 = load <3 x i16>, ptr %bpp1, align 1\n  %bpz1 = zext <3 x i16> %bpa1 to <3 x i32>\n  %bps = add <3 x i32> %bpz0, %bpz1\n  %bpc0 = shufflevector <3 x i32> %bps, <3 x i32> poison, <2 x i32> <i32 0, i32 1>\n  %bpc1 = shufflevector <3 x i32> %bps, <3 x i32> poison, <2 x i32> <i32 0, i32 2>\n  %bpsum = add <2 x i32> %bpc0, %bpc1\n  %bprnd = add <2 x i32> %bpsum, <i32 2, i32 2>\n  %bpavg = lshr <2 x i32> %bprnd, <i32 2, i32 2>\n  %bpover = icmp ugt <2 x i32> %bpavg, <i32 1023, i32 1023>\n  %bpclip = select <2 x i1> %bpover, <2 x i32> <i32 1023, i32 1023>, <2 x i32> %bpavg\n  %bpout = trunc <2 x i32> %bpclip to <2 x i16>\n  %bpdi = add i64 %bdr, %bx\n  %bpdp = getelementptr i16, ptr %dst, i64 %bpdi\n  store <2 x i16> %bpout, ptr %bpdp, align 1\n  br label %browEnd\nbrowEnd:\n  %bnextY = add i64 %bdy, 1\n  %bmoreY = icmp ult i64 %bnextY, %dh\n  br i1 %bmoreY, label %b3to2row, label %exit",
      "qsetup:\n  %srcW = add i64 %sw, 0\n  %srcH = add i64 %sh, 0\n  %srcStride = add i64 %sw, 0\n  %dstW = add i64 %dw, 0\n  %dstH = add i64 %dh, 0\n  %sx0_tab = alloca [4096 x i64], align 16\n  %sx1_tab = alloca [4096 x i64], align 16\n  %fx_tab = alloca [4096 x i32], align 16\n  %lastX = sub i64 %srcW, 1\n  %lastY = sub i64 %srcH, 1\n  %scaleX = shl i64 %srcW, 8\n  %scaleY = shl i64 %srcH, 8\n  %use_tab = icmp ule i64 %dstW, 4096\n  br label %check.tab",
      mkQ8Body true,
      "exit:\n  ret void\n}",
      "define weak_odr dso_local void @lean_native_extract_u16le_msb8(ptr %src, ptr %dst, i64 %n) " ++ attr ++ " {",
      "entry:\n  %lim = and i64 %n, -16\n  br label %vcond",
      "vcond:\n  %vi = phi i64 [ 0, %entry ], [ %vin, %vbody ]\n  %vm = icmp ult i64 %vi, %lim\n  br i1 %vm, label %vbody, label %cond",
      "vbody:\n  %vp = getelementptr i16, ptr %src, i64 %vi\n  %vd = getelementptr i8, ptr %dst, i64 %vi\n  %vb = load <16 x i16>, ptr %vp, align 1\n%vs = lshr <16 x i16> %vb, <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>\n%vt = trunc <16 x i16> %vs to <16 x i8>\n  store <16 x i8> %vt, ptr %vd, align 1\n  %vin = add i64 %vi, 16\n  br label %vcond",
      "cond:\n  %i = phi i64 [ %vi, %vcond ], [ %in, %body ]\n  %more = icmp ult i64 %i, %n\n  br i1 %more, label %body, label %exit",
      "body:\n  %p = getelementptr i16, ptr %src, i64 %i\n  %d = getelementptr i8, ptr %dst, i64 %i\n  %b = load i16, ptr %p, align 1\n  %s = lshr i16 %b, 2\n  %t = trunc i16 %s to i8\n  store i8 %t, ptr %d, align 1\n  %in = add i64 %i, 1\n  br label %cond",
      "exit:\n  ret void\n}"
    ]] ++ [String.intercalate "\n" [
      "; Packed Y/U/V filter: source and destination may alias exactly.",
      "declare <16 x i8> @llvm.umax.v16i8(<16 x i8>, <16 x i8>)",
      "declare <16 x i8> @llvm.umin.v16i8(<16 x i8>, <16 x i8>)",
      "define weak_odr dso_local void @lean_native_apply_filters_yuv420p_u8(ptr %src, ptr %dst, i64 %y_len, i64 %uv_len, i64 %flags) " ++ attr ++ " {",
      "entry:",
      "  %yf = and i64 %flags, 2",
      "  %cf = and i64 %flags, 1",
      "  %tonemap = icmp ne i64 %yf, 0",
      "  %csc = icmp ne i64 %cf, 0",
      "  %same_ptr = icmp eq ptr %src, %dst",
      "  %yvlen = and i64 %y_len, -16",
      "  %cvlen = and i64 %uv_len, -16",
      "  %su = getelementptr i8, ptr %src, i64 %y_len",
      "  %sv = getelementptr i8, ptr %su, i64 %uv_len",
      "  %du = getelementptr i8, ptr %dst, i64 %y_len",
      "  %dv = getelementptr i8, ptr %du, i64 %uv_len",
      "  br i1 %tonemap, label %yvcheck, label %ypass",
      "ypass:",
      "  br i1 %same_ptr, label %cdispatch, label %ycopycheck",
      "ycopycheck:",
      "  %y_pos = icmp ugt i64 %y_len, 0",
      "  br i1 %y_pos, label %ycopy, label %cdispatch",
      "ycopy:",
      "  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %y_len, i1 false)",
      "  br label %cdispatch",
      "yvcheck:",
      "  %yi = phi i64 [ 0, %entry ], [ %yn, %yvbody ]",
      "  %yvmore = icmp ult i64 %yi, %yvlen",
      "  br i1 %yvmore, label %yvbody, label %yscheck",
      "yvbody:",
      "  %ysp = getelementptr i8, ptr %src, i64 %yi",
      "  %ydp = getelementptr i8, ptr %dst, i64 %yi",
      "  %yb = load <16 x i8>, ptr %ysp, align 1",
      "  %ylo = call <16 x i8> @llvm.umax.v16i8(<16 x i8> %yb, <16 x i8> <i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16>)",
      "  %yhi = call <16 x i8> @llvm.umin.v16i8(<16 x i8> %ylo, <16 x i8> <i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235>)",
      "  store <16 x i8> %yhi, ptr %ydp, align 1",
      "  %yn = add i64 %yi, 16",
      "  br label %yvcheck",
      "yscheck:",
      "  %ysi = phi i64 [ %yi, %yvcheck ], [ %ysn, %ysbody ]",
      "  %ysmore = icmp ult i64 %ysi, %y_len",
      "  br i1 %ysmore, label %ysbody, label %cdispatch",
      "ysbody:",
      "  %yssp = getelementptr i8, ptr %src, i64 %ysi",
      "  %ysdp = getelementptr i8, ptr %dst, i64 %ysi",
      "  %ysb = load i8, ptr %yssp, align 1",
      "  %yslow = icmp ult i8 %ysb, 16",
      "  %yslo = select i1 %yslow, i8 16, i8 %ysb",
      "  %yshigh = icmp ugt i8 %yslo, 235",
      "  %yshi = select i1 %yshigh, i8 235, i8 %yslo",
      "  store i8 %yshi, ptr %ysdp, align 1",
      "  %ysn = add i64 %ysi, 1",
      "  br label %yscheck",
      "cdispatch:",
      "  br i1 %csc, label %cvcheck, label %cpass",
      "cpass:",
      "  br i1 %same_ptr, label %done, label %ccopycheck",
      "ccopycheck:",
      "  %uv2_len = shl i64 %uv_len, 1",
      "  %uv_pos = icmp ugt i64 %uv2_len, 0",
      "  br i1 %uv_pos, label %ccopy, label %done",
      "ccopy:",
      "  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %du, ptr align 1 %su, i64 %uv2_len, i1 false)",
      "  br label %done",
      "cvcheck:",
      "  %cvi = phi i64 [ 0, %cdispatch ], [ %cvn, %cvbody ]",
      "  %cvmore = icmp ult i64 %cvi, %cvlen",
      "  br i1 %cvmore, label %cvbody, label %cscheck",
      "cvbody:",
      "  %cvusp = getelementptr i8, ptr %su, i64 %cvi",
      "  %cvudp = getelementptr i8, ptr %du, i64 %cvi",
      "  %cvub = load <16 x i8>, ptr %cvusp, align 1",
      "  %cvuz = zext <16 x i8> %cvub to <16 x i32>",
      "  %cvu0 = sub <16 x i32> %cvuz, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>",
      "  %cvvsp = getelementptr i8, ptr %sv, i64 %cvi",
      "  %cvvdp = getelementptr i8, ptr %dv, i64 %cvi",
      "  %cvvb = load <16 x i8>, ptr %cvvsp, align 1",
      "  %cvvz = zext <16 x i8> %cvvb to <16 x i32>",
      "  %cvv0 = sub <16 x i32> %cvvz, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>",
      "  %cvua = mul <16 x i32> %cvu0, <i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004>",
      "  %cvubprod = mul <16 x i32> %cvv0, <i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74>",
      "  %cvusum = add <16 x i32> %cvua, %cvubprod",
      "  %cvuround = add <16 x i32> %cvusum, <i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512>",
      "  %cvushift = ashr <16 x i32> %cvuround, <i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10>",
      "  %cvuoff = add <16 x i32> %cvushift, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>",
      "  %cvulow = icmp slt <16 x i32> %cvuoff, <i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0>",
      "  %cvulo = select <16 x i1> %cvulow, <16 x i32> <i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0>, <16 x i32> %cvuoff",
      "  %cvuhigh = icmp sgt <16 x i32> %cvulo, <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>",
      "  %cvuhi = select <16 x i1> %cvuhigh, <16 x i32> <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>, <16 x i32> %cvulo",
      "  %cvubyte = trunc <16 x i32> %cvuhi to <16 x i8>",
      "  store <16 x i8> %cvubyte, ptr %cvudp, align 1",
      "  %cvva = mul <16 x i32> %cvu0, <i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42>",
      "  %cvvbprod = mul <16 x i32> %cvv0, <i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986>",
      "  %cvvsum = add <16 x i32> %cvva, %cvvbprod",
      "  %cvvround = add <16 x i32> %cvvsum, <i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512>",
      "  %cvvshift = ashr <16 x i32> %cvvround, <i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10>",
      "  %cvvoff = add <16 x i32> %cvvshift, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>",
      "  %cvvlow = icmp slt <16 x i32> %cvvoff, <i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0>",
      "  %cvvlo = select <16 x i1> %cvvlow, <16 x i32> <i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0>, <16 x i32> %cvvoff",
      "  %cvvhigh = icmp sgt <16 x i32> %cvvlo, <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>",
      "  %cvvhi = select <16 x i1> %cvvhigh, <16 x i32> <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>, <16 x i32> %cvvlo",
      "  %cvvbyte = trunc <16 x i32> %cvvhi to <16 x i8>",
      "  store <16 x i8> %cvvbyte, ptr %cvvdp, align 1",
      "  %cvn = add i64 %cvi, 16",
      "  br label %cvcheck",
      "cscheck:",
      "  %csi = phi i64 [ %cvi, %cvcheck ], [ %csn, %csbody ]",
      "  %csmore = icmp ult i64 %csi, %uv_len",
      "  br i1 %csmore, label %csbody, label %done",
      "csbody:",
      "  %csusp = getelementptr i8, ptr %su, i64 %csi",
      "  %csudp = getelementptr i8, ptr %du, i64 %csi",
      "  %csub = load i8, ptr %csusp, align 1",
      "  %csuz = zext i8 %csub to i32",
      "  %csu0 = sub i32 %csuz, 128",
      "  %csvsp = getelementptr i8, ptr %sv, i64 %csi",
      "  %csvdp = getelementptr i8, ptr %dv, i64 %csi",
      "  %csvb = load i8, ptr %csvsp, align 1",
      "  %csvz = zext i8 %csvb to i32",
      "  %csv0 = sub i32 %csvz, 128",
      "  %csua = mul i32 %csu0, 1004",
      "  %csubprod = mul i32 %csv0, -74",
      "  %csusum = add i32 %csua, %csubprod",
      "  %csuround = add i32 %csusum, 512",
      "  %csushift = ashr i32 %csuround, 10",
      "  %csuoff = add i32 %csushift, 128",
      "  %csulow = icmp slt i32 %csuoff, 0",
      "  %csulo = select i1 %csulow, i32 0, i32 %csuoff",
      "  %csuhigh = icmp sgt i32 %csulo, 255",
      "  %csuhi = select i1 %csuhigh, i32 255, i32 %csulo",
      "  %csubyte = trunc i32 %csuhi to i8",
      "  store i8 %csubyte, ptr %csudp, align 1",
      "  %csva = mul i32 %csu0, -42",
      "  %csvbprod = mul i32 %csv0, 986",
      "  %csvsum = add i32 %csva, %csvbprod",
      "  %csvround = add i32 %csvsum, 512",
      "  %csvshift = ashr i32 %csvround, 10",
      "  %csvoff = add i32 %csvshift, 128",
      "  %csvlow = icmp slt i32 %csvoff, 0",
      "  %csvlo = select i1 %csvlow, i32 0, i32 %csvoff",
      "  %csvhigh = icmp sgt i32 %csvlo, 255",
      "  %csvhi = select i1 %csvhigh, i32 255, i32 %csvlo",
      "  %csvbyte = trunc i32 %csvhi to i8",
      "  store i8 %csvbyte, ptr %csvdp, align 1",
      "  %csn = add i64 %csi, 1",
      "  br label %cscheck",
      "done:",
      "  ret void",
      "}"
    ]] ++ aarch64MultiVariantStr)

end LeanNative.Backend.LLVMAst.Emit
