import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean

/-- Check the complete axiom dependencies of one declaration. -/
def auditMatheronDeclaration (name : Name) : CoreM Unit := do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let deps ← collectAxioms name
  for ax in deps do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"'{name}' depends on axioms: {deps.qsort Name.lt |>.toList}"

/-- Check every public declaration in the project namespace, including the
transitive dependencies of private lemmas used in its proof. -/
def auditMatheron : CoreM Unit := do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    if (`Matheron).isPrefixOf name && !name.isInternal
    then acc.push name else acc
  if names.isEmpty then throwError "No Matheron declarations found"
  for name in names.qsort Name.lt do
    auditMatheronDeclaration name
