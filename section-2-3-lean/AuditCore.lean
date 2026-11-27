import ChenSections

open Lean Elab Command

run_cmd do
  let environment ← getEnv
  if (environment.find? `riemannHypothesis).isSome then
    throwError "The explicit GRH development loaded the upstream RH proof"
  if (environment.find? `LFunction_eq_zero_re_of_isPrimitive).isSome then
    throwError "The explicit GRH development loaded the upstream Dirichlet critical-line proof"
  logInfo "The core proofs use the explicit GRH input."
