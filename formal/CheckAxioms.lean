module

import Formal
import all Formal.GraphKernel
import all Formal.Projection
import all Formal.ScalingWall
import all Formal.WireCodec
import all Formal.FieldCT
import Lean.Elab.Print

open Lean Elab Command

/- Print the axiom report for the five modules, including their private lemmas.
    Reject unexpected assumptions and axiom declarations. -/
run_cmd do
  let env ← getEnv
  let moduleNames := #[`Formal.GraphKernel, `Formal.Projection, `Formal.ScalingWall,
    `Formal.WireCodec, `Formal.FieldCT]
  let modules := moduleNames.filterMap env.getModuleIdx?
  unless modules.size == moduleNames.size do
    throwError "The axiom audit requires all five formalization modules"
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut theorems := #[`Isograph.lexRankEquiv, `Isograph.gf64Equiv]
  for (name, info) in env.constants do
    if (env.getModuleIdxFor? name).any modules.contains then
      match info with
      | .axiomInfo _ => throwError "Unexpected axiom declaration: {name}"
      | .thmInfo _ => theorems := theorems.push name
      | _ => pure ()
  for name in (theorems.qsort Name.lt) do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
    let id := mkCIdent name
    elabCommand (← `(#print axioms $id))


