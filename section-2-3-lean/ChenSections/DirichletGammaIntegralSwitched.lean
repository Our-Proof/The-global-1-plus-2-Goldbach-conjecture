import ChenSections.DirichletGammaIntegralSupported
import ChenSections.DirichletGammaIntegralSpectral
import ChenSections.DirichletGammaIntegralWindowNumerics
import ChenSections.LowerSwitchedProofFourierTest

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open MeasureTheory Complex Set Zeta23 DirichletWindowFormula
open LowerSwitchedProofFourierTest LowerSwitchedProofFourierShape LowerSwitchedProofLongNumerics
open LowerSwitchedProofFourierMass

theorem switched_test_support (l τ : ℝ) : Function.support (test l τ) ⊆ Ici (243/16-0.1) := by
  intro u hu
  have hwu : weight l u ≠ 0 := by
    intro h
    exact hu (by simp [test,h])
  exact (show (243/16-0.1:ℝ)=15.0875 by norm_num) ▸ (weight_support l hwu).1

theorem switched_gamma_bound {l : ℝ} (hB : 243/16 ≤ plateauEnd l) (τ : ℝ) {b : ℝ}
    (hb : 1/4≤b) (hb' : b<1) :
    ‖gammaIntegral (test l τ) b‖ ≤
      massCap l*Real.exp (-(243/16-0.1)/2)/(1-Real.exp (-2*(243/16-0.1))) := by
  obtain ⟨C,hC⟩ := modulated_decay hB τ
  apply supported_gamma_bound (test_continuous l τ) ((test_continuous l τ).integrable_of_hasCompactSupport
    (test_compact l τ)) hC hb hb' (by norm_num) (switched_test_support l τ)
  simp_rw [test_norm]
  exact integral_weight hB

theorem switched_spectralArch_bound {l : ℝ} (hB : 243/16 ≤ plateauEnd l) (τ : ℝ)
    {κ : ℕ} (hκ : κ≤1) (q : ℕ) : ‖spectralArch κ q (test l τ)‖ ≤
      massCap l*Real.exp (-(243/16-0.1)/2)/(1-Real.exp (-2*(243/16-0.1))) := by
  obtain ⟨C,hC⟩ := modulated_decay hB τ
  have hzero : test l τ 0 = 0 := by
    by_contra hz
    have h := switched_test_support l τ hz
    norm_num [mem_Ici] at h
  rw [spectralArch_eq (test_continuous l τ) ((test_continuous l τ).integrable_of_hasCompactSupport
    (test_compact l τ)) hC hκ,hzero,zero_mul,add_zero]
  have hκ' : (κ:ℝ) ≤ 1 := by exact_mod_cast hκ
  exact switched_gamma_bound hB τ (by linarith [Nat.cast_nonneg (α:=ℝ) κ]) (by linarith)

theorem switched_spectralArch_numerics (τ : ℝ) {κ : ℕ} (hκ : κ≤1) (q : ℕ) :
    ‖spectralArch κ q (test (65/16) τ)‖ ≤ 0.00026 ∧ ‖spectralArch κ q (test 9 τ)‖ ≤ 0.000135 := by
  have bound {l H : ℝ} (hB : 243/16 ≤ plateauEnd l) (hH : massCap l ≤ H) (hpos : 0≤H) :
      ‖spectralArch κ q (test l τ)‖ ≤ H*0.00054 := by
    have h := switched_spectralArch_bound hB τ hκ q
    rw [mul_div_assoc] at h
    have hr : 0 ≤ Real.exp (-(243/16-0.1)/2)/(1-Real.exp (-2*(243/16-0.1))) :=
      div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
    exact h.trans (mul_le_mul hH switched_geometric_factor hr hpos)
  constructor
  · exact (bound (by norm_num [plateauEnd]) integrated_windows.1.1 (by norm_num)).trans (by norm_num)
  · exact (bound (by norm_num [plateauEnd]) integrated_windows.2.1 (by norm_num)).trans (by norm_num)

end
end ChenSections.DirichletGammaIntegral
