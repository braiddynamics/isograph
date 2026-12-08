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
import all IsographCore.Verification.RMRange
import all IsographCore.Verification.RMWalsh
import all IsographCore.Verification.ArrayRepeat
import Lean.Elab.Print

open Lean Elab Command

set_option Aeneas.customDoElab false

private def auxTokens : Array String := #[
  "._proof_", "._simp_", "._unary", "._sparseCasesOn_",
  ".eq_", ".match_", ".congr_simp", ".mvcgen_spec",
  ".mk.inj", ".mk.sizeOf_spec", ".brecOn", ".arg_pusher", "._arg_pusher",
  "instFact"
]

private def isCompilerAux (env : Environment) (declName : Name) : Bool :=
  let s := declName.toString
  auxTokens.any (fun tok => (s.splitOn tok).length > 1) ||
    Lean.isStructure env declName.getPrefix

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
  let mut publicTheorems : Array Name := #[]
  let mut privateTheorems : Array Name := #[]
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
            if !isCompilerAux env declName then
              if Lean.isPrivateName declName then
                privateTheorems := privateTheorems.push declName
              else
                publicTheorems := publicTheorems.push declName
  let userTheorems := publicTheorems ++ privateTheorems
  if userTheorems.isEmpty then
    throwError "No verification theorems were loaded"
  for theoremName in userTheorems.qsort Name.lt do
    let id := mkCIdent theoremName
    elabCommand (← `(#print axioms $id))
  logInfo m!"Public user-written theorems/lemmas: {publicTheorems.size}"
  logInfo m!"Private user-written helper theorems/lemmas: {privateTheorems.size}"
  logInfo m!"Total audited kernel declarations (including compiler-generated proofs): {declarations} across {modules.size} modules."
