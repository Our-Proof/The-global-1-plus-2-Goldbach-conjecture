import Section4
import Lean.Util.CollectAxioms

open Lean Elab Command

-- These type annotations deliberately retain the unproved analytic input.
#check (Section4.section_four_of_uniform_bounds :
  Section4.UniformAnalyticBounds → Section4.Proposition41)
#check Section4.section_four_additive_of_uniform_bounds
#check (Section4.section_four_of_concrete_bounds :
  Section4.ConcreteAnalyticBounds → Section4.Proposition41)
#check Section4.section_four_additive_of_concrete_bounds

-- Audit every exported theorem, not merely a hand-selected sample.
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun names n info =>
    if (`Section4).isPrefixOf n && info.isTheorem && !n.isInternal then names.push n else names
  if names.isEmpty then throwError "No Section4 theorems found"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in names.qsort Name.lt do
    let dependencies ← collectAxioms n
    unless dependencies.all (allowed.contains ·) do
      throwError "{n} uses unapproved axioms {dependencies}"
    logInfo m!"AUDITED {n} {dependencies}"
  logInfo m!"AUDIT COUNT {names.size}"
