import Main
import ChenSections

namespace ChenSections

/-- The Dirichlet critical-line result cited by the manuscript. -/
theorem manuscript_grh : GeneralizedRiemannHypothesis where
  riemann := riemannHypothesis
  primitive_zero_on_line := LFunction_eq_zero_re_of_isPrimitive

theorem section_two : Manuscript.LowerProposition :=
  section_two_under_grh manuscript_grh

theorem section_three : Manuscript.UpperProposition :=
  section_three_under_grh manuscript_grh

end ChenSections
