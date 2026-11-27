import ChenSections.Assembly
import ChenSections.GRHHypotheses
import ChenSections.IntegratedZetaPerronFormula
import ChenSections.LowerOrdinaryProofComplete
import ChenSections.LowerSwitchedProofComplete
import ChenSections.UpperBranchComplete

namespace ChenSections

/-- Proposition `first-paper` in Section 2 of the manuscript. -/
theorem section_two_under_grh (grh : GeneralizedRiemannHypothesis) :
    Manuscript.LowerProposition := by
  letI : GeneralizedRiemannHypothesis := grh
  apply lower_proposition_of_prime_bounds LowerOrdinaryProof.first_cell_ordinary_prime_score
  intro N _ hlo hhi
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hlo)
  exact LowerSwitchedProofComplete.sharp_charge hN hlo hhi IntegratedZetaPerron.integrated_psi_bound

/-- Proposition `tail` in Section 3 of the manuscript. -/
theorem section_three_under_grh (grh : GeneralizedRiemannHypothesis) :
    Manuscript.UpperProposition := by
  letI : GeneralizedRiemannHypothesis := grh
  exact UpperBranchComplete.upper_proposition_of_integrated_psi IntegratedZetaPerron.integrated_psi_bound

theorem lower_range_representation (grh : GeneralizedRiemannHypothesis) (N : ℕ)
    (he : Even N) (hlo : 42.83 ≤ Real.log N) (hhi : Real.log N ≤ 43) :
    Manuscript.HasRepresentation N :=
  Manuscript.representation_of_lower (section_two_under_grh grh) N he hlo hhi

theorem upper_range_representation (grh : GeneralizedRiemannHypothesis) (N : ℕ)
    (he : Even N) (hlo : 4600 ≤ Real.log N) :
    Manuscript.HasRepresentation N :=
  Manuscript.representation_of_upper (section_three_under_grh grh) N he hlo

end ChenSections
