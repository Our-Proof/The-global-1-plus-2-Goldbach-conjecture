import ChenSections.SharedWindowsLongPolynomial

namespace ChenSections.LongWindows

open Polynomial Real LowerSwitch
noncomputable section

theorem profilePolynomial_bounds {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 ≤ profilePolynomial.eval z ∧ |profilePolynomial.eval z| ≤ 4/27 := by
  have he : profilePolynomial.eval z = z*switchedWeight z := by
    rw [principalKernel_coefficients]
    simp [profilePolynomial]; ring
  have h₀ := mul_nonneg hz (switchedWeight_nonneg hz hz')
  rw [he,abs_of_nonneg h₀]
  exact ⟨h₀,principalKernel_upper hz hz'⟩

theorem density_bounds {scale x : ℝ} (hx0 : 0 < x) (hl : 15 ≤ log x)
    (hz : 0 ≤ scale*x) (hz' : scale*x ≤ 1) :
    |polynomialKernel profilePolynomial 1 1 scale x| ≤ (4/27)/(x*log x) ∧
    |densitySlope scale x| ≤ 3.3/(x^2*log x) ∧
    |densityCurvature scale x| ≤ 3/(x^3*log x) := by
  have hlog : 0 < log x := by linarith
  let z := scale*x
  have hP := (profilePolynomial_bounds hz hz').2
  obtain ⟨hE,hF,hC⟩ := euler_bounds hz hz'
  have h0 : 0 ≤ (4/27:ℝ) := by norm_num
  have hPD := div_le_div₀ h0 hP (by norm_num : (0:ℝ)<15) hl
  have hPD2 := div_le_div₀ h0 hP (by norm_num : (0:ℝ)<15^2)
    ((sq_le_sq₀ (by norm_num : (0:ℝ)≤15) hlog.le).mpr hl)
  have hEF := (abs_add_le _ _).trans (add_le_add hE hF)
  have hEFD := div_le_div₀ (by norm_num : (0:ℝ)≤3.2+3.4) hEF (by norm_num : (0:ℝ)<15) hl
  have hs : densitySlope scale x =
      ((eulerMinus profilePolynomial 1).eval z - profilePolynomial.eval z/log x)/(x^2*log x) := by
    unfold densitySlope polynomialKernel z
    field_simp [hx0.ne',hlog.ne'] <;> ring
  have hc : densityCurvature scale x =
      ((eulerMinus (eulerMinus profilePolynomial 1) 2).eval z -
      ((eulerMinus profilePolynomial 1).eval z + (eulerMinus profilePolynomial 2).eval z)/log x +
      2*(profilePolynomial.eval z/(log x)^2))/(x^3*log x) := by
    unfold densityCurvature polynomialKernel z
    field_simp [hx0.ne',hlog.ne']; ring
  constructor
  · simpa [polynomialKernel,abs_div,abs_of_pos hx0,abs_of_pos hlog] using
      div_le_div_of_nonneg_right hP (mul_nonneg hx0.le hlog.le)
  constructor
  · rw [hs,abs_div,abs_of_pos (mul_pos (sq_pos_of_pos hx0) hlog)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos hlog]
    exact (add_le_add hE hPD).trans (by norm_num)
  · rw [hc,abs_div,abs_of_pos (mul_pos (pow_pos hx0 3) hlog)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_sub _ _) le_rfl).trans
    rw [abs_div,abs_of_pos hlog,abs_mul,abs_div,abs_of_pos (sq_pos_of_pos hlog)]
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add (add_le_add hC hEFD) (mul_le_mul_of_nonneg_left hPD2 (by norm_num))).trans
       (by norm_num)

theorem density_endpoint (V : ℝ) (hV : 0 < V) :
    polynomialKernel profilePolynomial 1 1 (exp (-V)) (exp V) = 0 ∧
    |densitySlope (exp (-V)) (exp V)| ≤ 1/((exp V)^2*V) := by
  have h := exp_pos V
  have hp : profilePolynomial.eval 1 = 0 := by norm_num [profilePolynomial]
  have he : |(eulerMinus profilePolynomial 1).eval 1| ≤ 1 := by norm_num [eulerMinus,profilePolynomial]
  simp only [densitySlope,polynomialKernel,←exp_add,neg_add_cancel,exp_zero,hp,zero_div,sub_zero,
    log_exp,pow_one,true_and,abs_div,abs_of_pos (mul_pos (sq_pos_of_pos h) hV)]
  exact div_le_div_of_nonneg_right he (by positivity)

end
end ChenSections.LongWindows
