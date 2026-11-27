import ChenSections.LowerSwitch
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The long-column smoothing profile and the derivative used on a lower ramp. -/
namespace ChenSections.LongWindows

open Real Polynomial ChenSections.LowerSwitch
noncomputable section

def profilePolynomial : Polynomial ℝ :=
  X^2 - C (44/43)*X^3 + C (1/86)*X^4 + C (1/258)*X^5 +
    C (1/516)*X^6 + C (1/172)*X^7

def profile (v : ℝ) : ℝ := exp (-v) * switchedWeight (exp (-v))

theorem profile_eq (v : ℝ) : profile v = profilePolynomial.eval (exp (-v)) := by
  rw [profile, principalKernel_coefficients]
  simp [profilePolynomial]; ring

theorem profile_hasDerivAt (v : ℝ) : HasDerivAt profile
    (profilePolynomial.derivative.eval (exp (-v)) * (-exp (-v))) v := by
  simp_rw [funext profile_eq]
  convert (profilePolynomial.hasDerivAt (exp (-v))).comp v
    ((Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)) using 1 <;> first | rfl | simp | ring

private theorem monomial_le_one {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (k : ℕ) :
    0 ≤ z^k ∧ z^k ≤ 1 := ⟨pow_nonneg hz _, pow_le_one₀ hz hz'⟩

theorem profile_derivative_bound {v : ℝ} (hv : 0 ≤ v) :
    |deriv profile v| ≤ 1.19 := by
  rw [(profile_hasDerivAt v).deriv]
  let z := exp (-v)
  have h₀ : 0 ≤ z := (exp_pos _).le
  have h₁ : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  change |profilePolynomial.derivative.eval z * (-z)| ≤ 1.19
  have hbase : |z^2*(3*z-2)| ≤ 1 := by
    rw [abs_le]
    constructor
    · by_cases h : z ≤ 2/3
      · have ht := sq_nonneg ((2/3:ℝ)-z)
        have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2/3+z by linarith)
        nlinarith only [hh, pow_nonneg h₀ 3]
      · nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 3*z-2 by linarith)]
    · nlinarith [mul_le_mul_of_nonneg_left (show 3*z-2 ≤ 1 by linarith) (sq_nonneg z),
        (monomial_le_one h₀ h₁ 2).2]
  have he : profilePolynomial.derivative.eval z * (-z) =
      z^2*(3*z-2) + (3/43)*z^3 - (4/86)*z^4 - (5/258)*z^5 -
        (6/516)*z^6 - (7/172)*z^7 := by
    simp [profilePolynomial]; ring
  have h₃ := monomial_le_one h₀ h₁ 3
  have h₄ := monomial_le_one h₀ h₁ 4
  have h₅ := monomial_le_one h₀ h₁ 5
  have h₆ := monomial_le_one h₀ h₁ 6
  have h₇ := monomial_le_one h₀ h₁ 7
  rw [he, abs_le]
  obtain ⟨hl,hu⟩ := abs_le.mp hbase
  constructor <;> linarith

theorem profile_bounds {v : ℝ} (hv : 0 ≤ v) : 0 ≤ profile v ∧ profile v ≤ 4/27 := by
  have hz : exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨mul_nonneg (exp_pos _).le (switchedWeight_nonneg (exp_pos _).le hz),
    principalKernel_upper (exp_pos _).le hz⟩

theorem profile_zero_at_left : profile 0 = 0 := by
  simp [profile, switchedWeight]

/-- Integral of the absolute second-derivative envelope for one monomial,
after factoring out exp(−T/2)/T. -/
def curvatureFactor (k : ℕ) (T : ℝ) : ℝ :=
  ((((k:ℝ)-1)*(k-2)+(2*k-3)/T+2/T^2) / ((k:ℝ)-1/2))

theorem curvature_sum_bound :
    curvatureFactor 2 15.0875 + (44/43)*curvatureFactor 3 15.0875 +
      (1/86)*curvatureFactor 4 15.0875 + (1/258)*curvatureFactor 5 15.0875 +
      (1/516)*curvatureFactor 6 15.0875 + (1/172)*curvatureFactor 7 15.0875 <
      1.03 := by norm_num [curvatureFactor]

/-- Numerical budget for the direct ramp: the upper endpoint, the smooth
curvature, its mixed ramp derivative, and the derivative jumps at both knots. -/
theorem ramp_error_budget :
    0.047 * Real.exp (-(15.0875/2)) / 15.0875 *
      (1 + 1.03 + 2*1.19 + (3+2/15.0875)*(4/27) + 20*(4/27)) < 0.0000133 := by
  have hx := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 15.0875/2) 16
  have hlow : (1850:ℝ) ≤ Real.exp (15.0875/2) := by
    refine le_trans ?_ hx
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Real.exp_neg]
  have hp : 0 < Real.exp (15.0875/2) := Real.exp_pos _
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1850) hlow
  simp only [one_div] at hi
  norm_num at hi ⊢
  linarith

theorem two_ramp_error_budget :
    (3*43/2:ℝ)*1.123*(0.5+0.5)*0.0000133 < 0.00109390 := by norm_num

end
end ChenSections.LongWindows
