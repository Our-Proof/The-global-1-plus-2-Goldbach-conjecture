import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ChenSections.DirichletGammaIntegral
open Real

set_option maxHeartbeats 1200000 in
theorem switched_geometric_factor :
    Real.exp (-(243/16-0.1)/2)/(1-Real.exp (-2*(243/16-0.1))) ≤ 0.00054 := by
  have he : 1875 ≤ Real.exp ((243/16-0.1)/2) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 20)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hhalf : Real.exp (-(243/16-0.1)/2) ≤ 1/1875 := by
    rw [neg_div,Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have hfull : Real.exp (-2*(243/16-0.1)) ≤ 1/1875 :=
    (Real.exp_le_exp.mpr (by norm_num : -2*(243/16-0.1:ℝ) ≤ -(243/16-0.1)/2)).trans hhalf
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

end ChenSections.DirichletGammaIntegral
