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
  let mut theorems := #[]
  let mut declarations := #[]
  for (name, info) in env.constants do
    if (env.getModuleIdxFor? name).any modules.contains then
      declarations := declarations.push name
      match info with
      | .axiomInfo _ => throwError "Unexpected axiom declaration: {name}"
      | .thmInfo _ => theorems := theorems.push name
      | _ => pure ()
  for name in declarations do
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
  for name in ((theorems ++ #[`Isograph.lexRankEquiv, `Isograph.gf64Equiv, `Isograph.rsConcreteDecoder]).qsort Name.lt) do
    let id := mkCIdent name
    elabCommand (← `(#print axioms $id))
  logInfo m!"Audited {theorems.size} theorems and lemmas across {modules.size} modules."
