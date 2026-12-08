module

import Formal
import all Formal.GraphKernel
import all Formal.Projection
import all Formal.ScalingWall
import all Formal.WireCodec
import all Formal.FieldCT
import all Formal.RMCodec
import all Formal.RSDecoder
import all Formal.FixedWeight
import Lean.Elab.Print

open Lean Elab Command

private def auxTokens : Array String := #[
  "._proof_", "._simp_", "._unary", "._sparseCasesOn_",
  ".eq_", ".match_", ".congr_simp", ".mvcgen_spec",
  ".mk.inj", ".mk.sizeOf_spec", ".brecOn", ".arg_pusher", "._arg_pusher",
  "instFact"
]

private def isCompilerAux (env : Environment) (name : Name) : Bool :=
  let s := name.toString
  auxTokens.any (fun tok => (s.splitOn tok).length > 1) ||
    Lean.isStructure env name.getPrefix

/- Print the axiom report for the eight modules, including their private lemmas.
    Reject unexpected assumptions and axiom declarations. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := #[`Formal.GraphKernel, `Formal.Projection, `Formal.ScalingWall,
    `Formal.WireCodec, `Formal.FieldCT, `Formal.RMCodec, `Formal.RSDecoder, `Formal.FixedWeight]
  let modules := moduleNames.filterMap env.getModuleIdx?
  unless modules.size == moduleNames.size do
    throwError "The axiom audit requires all eight formalization modules"
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut publicTheorems : Array Name := #[]
  let mut privateTheorems : Array Name := #[]
  let mut declarations : Array Name := #[]
  for (name, info) in env.constants do
    if (env.getModuleIdxFor? name).any modules.contains then
      declarations := declarations.push name
      match info with
      | .axiomInfo _ => throwError "Unexpected axiom declaration: {name}"
      | .thmInfo _ =>
        if !isCompilerAux env name then
          if Lean.isPrivateName name then
            privateTheorems := privateTheorems.push name
          else
            publicTheorems := publicTheorems.push name
      | _ => pure ()
  for name in declarations do
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
  let userTheorems := publicTheorems ++ privateTheorems
  for name in ((userTheorems ++ #[`Isograph.lexRankEquiv, `Isograph.gf64Equiv, `Isograph.rsConcreteDecoder]).qsort Name.lt) do
    let id := mkCIdent name
    elabCommand (← `(#print axioms $id))
  logInfo m!"Public user-written theorems/lemmas: {publicTheorems.size}"
  logInfo m!"Private user-written helper theorems/lemmas: {privateTheorems.size}"
  logInfo m!"Total audited kernel declarations (including compiler-generated proofs): {declarations.size} across {modules.size} modules."
