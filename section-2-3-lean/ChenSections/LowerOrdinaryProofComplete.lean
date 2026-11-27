import ChenSections.GRHHypotheses
import ChenSections.LowerOrdinaryProofNativePoisson
import ChenSections.IntegratedZetaPerronFormula

namespace ChenSections.LowerOrdinaryProof
open LowerRowProof Manuscript LowerArithmetic Zeta23.ThmE
noncomputable section

/-- The ordinary quadratic score in the first cell. -/
theorem first_cell_ordinary_prime_score [GeneralizedRiemannHypothesis] (N : ℕ) (he : Even N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43) :
    0.19019*(((N : ℝ)/6)*lowerProduct N) < ordinaryPrimeScore N :=
  ordinaryPrimeScore_of_integrated_psi IntegratedZetaPerron.integrated_psi_bound N he hlo hhi

end
end ChenSections.LowerOrdinaryProof
