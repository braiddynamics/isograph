module

import IsographCore
import all IsographCore.Extraction.Funs
import all IsographCore.Extraction.Types
import all IsographCore.Assumptions.FunsExternal
import all IsographCore.Assumptions.TypesExternal
import all IsographCore.Verification.Scalars
import all IsographCore.Verification.Sampling
import all IsographCore.Verification.Wire
import all IsographCore.Verification.SliceEquality
import all IsographCore.Verification.RMInput
import all IsographCore.Verification.RMMasks
import all IsographCore.Verification.ArrayRepeat
import Lean.Elab.Print

open Lean Elab Command

set_option Aeneas.customDoElab false

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let verification := `IsographCore.Verification
  let scopes := #[verification, `IsographCore.Extraction, `IsographCore.Assumptions]
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let modules := env.allImportedModuleNames.filter (fun m => scopes.any (·.isPrefixOf m))
  let indices := modules.filterMap env.getModuleIdx?
  let proofs := (modules.filter (verification.isPrefixOf ·)).filterMap env.getModuleIdx?
  let mut declarations : Nat := 0
  let mut theorems : Array Name := #[]
  for entry in env.constants do
    let declName := entry.1
    let declInfo := entry.2
    if let some i := env.getModuleIdxFor? declName then
      if indices.contains i then
        declarations := declarations + 1
        if let .axiomInfo _ := declInfo then
          throwError "Unexpected axiom declaration {declName}"
        for ax in ← collectAxioms declName do
          unless allowed.contains ax do
            throwError "{declName} depends on unexpected axiom {ax}"
        if proofs.contains i then
          if let .thmInfo _ := declInfo then
            theorems := theorems.push declName
  if theorems.isEmpty then
    throwError "No verification theorems were loaded"
  for theoremName in theorems.qsort Name.lt do
    let id := mkCIdent theoremName
    elabCommand (← `(#print axioms $id))
  logInfo m!"Audited {theorems.size} verification theorems and {declarations} declarations across {modules.size} modules."
