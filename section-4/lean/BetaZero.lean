import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SectionFour

/-- The real expression in the unfactored branch of smoothing.py's
beta_zero_bound, before outward rounding. The argument is log of the modulus. -/
noncomputable def betaZero (u : ℝ) : ℝ :=
  max (3/5) ((50/193)*u - 115/386 + (3/5)*Real.exp (-u/2))

theorem betaZero_nonneg (u : ℝ) : 0 ≤ betaZero u :=
  (by norm_num : (0:ℝ) ≤ 3/5).trans (le_max_left _ _)

theorem betaZero_eq_of_le_one {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    betaZero u = 3/5 := by
  apply max_eq_left
  have he : Real.exp (-u/2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Beyond u=1 the decrease of the exponential term is dominated by the
increase of the affine term. On [0,1] the outer maximum is constant. -/
theorem betaZero_monotoneOn : MonotoneOn betaZero (Set.Ici 0) := by
  intro x hx y _ hxy
  by_cases hsmall : x ≤ 1
  · rw [betaZero_eq_of_le_one hx hsmall]
    exact le_max_left _ _
  apply max_le_max_left
  have heBound : Real.exp (-x/2) ≤ 2/3 := by
    have hden : (3/2 : ℝ) ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
    calc
      Real.exp (-x/2) = 1 / Real.exp (x/2) := by rw [neg_div, Real.exp_neg, one_div]
      _ ≤ 1 / (3/2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hden
      _ = 2/3 := by norm_num
  have hstep : 1 - Real.exp (-(y-x)/2) ≤ (y-x)/2 := by
    linarith [Real.add_one_le_exp (-(y-x)/2)]
  have hdrop := (mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-x/2)).le).trans
    (mul_le_mul_of_nonneg_right heBound (by linarith : 0 ≤ (y-x)/2))
  have hsplit : Real.exp (-y/2) = Real.exp (-x/2) * Real.exp (-(y-x)/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  nlinarith only [hxy, hdrop]

end SectionFour
