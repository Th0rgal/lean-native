import LeanNative.Proofs.Ingest.IngestSimCallFinal

/-!
# Track C: `ingest_sound_final`

C4's `ingest_sound` with its two call-step interface hypotheses discharged by stream C2
(`fapLocalSim_holds`, `fapExtSim_holds`). Every remaining hypothesis is either checked (`ProgInFragment`,
`progSimFrag`, `MangleInjective`, `ingestDecls … = .ok`, `InputsConform`) or the stated oracle/FFI boundary
(`OracleAgree`, `ShimAgree`, `ExtResultsConform`).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

theorem ingest_sound_final {lp : LProg} {progN : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)}
    (hP : ProgInFragment lp callees = true) (hPF : progSimFrag lp callees = true)
    (hX : ExtResultsConform callees lp.extCall)
    (hO : OracleAgree callees lp.extCall progN.extCall) (hShim : ShimAgree progN)
    (hm : ingestDecls pkgPfx callees lp.decls = .ok progN.decls)
    (hs : MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true)
    {d : Lean.Compiler.LCNF.Decl .impure} (hd : d ∈ lp.decls) {dN : LNIR0.Decl}
    (hlow : lowerImpureDecl d pkgPfx 16384 callees = .ok dN)
    {code : Lean.Compiler.LCNF.Code .impure} (hcode : d.value = .code code)
    {args : List Val} {h : Heap} (hI : InputsConform d args h)
    {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {Q : Val → Heap → Prop} (hev : LCNFEval lp ρ [] h code Q) :
    ∃ envN, bindParamList dN.params args [] = some envN ∧
      OmniEval progN envN [] h dN.body Q ∧
      ∃ r, tclsOf? (retTypeExpr (d.params.size + 4) d.type) = some r ∧
        OmniEval progN envN [] h dN.body (fun v h' => Q v h' ∧ ValConf r v ∧ HeapConf h') :=
  ingest_sound hP hPF hX hO hShim hm hs fapLocalSim_holds fapExtSim_holds hd hlow hcode hI hbind hev

end LeanNative.Proofs.Ingest
