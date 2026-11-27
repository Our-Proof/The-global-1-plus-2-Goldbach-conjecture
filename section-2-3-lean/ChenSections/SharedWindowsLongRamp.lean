import ChenSections.SharedWindowsLongEnvelope

namespace ChenSections.LongWindows

open Real
noncomputable section

def lowerRamp (T x : ℝ) := 10*(log x-T)
def rampKernel (T scale x : ℝ) := lowerRamp T x * polynomialKernel profilePolynomial 1 1 scale x
def rampSlope (T scale x : ℝ) :=
  (10/x)*polynomialKernel profilePolynomial 1 1 scale x + lowerRamp T x*densitySlope scale x
def rampCurvature (T scale x : ℝ) :=
  -(10/x^2)*polynomialKernel profilePolynomial 1 1 scale x +
    (20/x)*densitySlope scale x + lowerRamp T x*densityCurvature scale x

private theorem lowerRamp_deriv (T : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lowerRamp T) (10/x) x := by
  change HasDerivAt (fun y : ℝ => 10*(log y-T)) (10/x) x
  rw [div_eq_mul_inv]
  exact ((hasDerivAt_log hx.ne').sub_const T).const_mul (10:ℝ)

theorem rampKernel_deriv (T scale : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (rampKernel T scale) (rampSlope T scale x) x := by
  exact (lowerRamp_deriv T (zero_lt_one.trans hx)).mul (density_hasDerivAt scale hx)

theorem rampSlope_deriv (T scale : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (rampSlope T scale) (rampCurvature T scale x) x := by
  have hx0 := zero_lt_one.trans hx
  have hrec : HasDerivAt (fun x : ℝ => 10/x) (-(10/x^2)) x := by
    convert (hasDerivAt_const x (10:ℝ)).div (hasDerivAt_id x) hx0.ne' using 1
    · rfl
    · simp [neg_div]
  have h := (hrec.mul (density_hasDerivAt scale hx)).add
    ((lowerRamp_deriv T hx0).mul (densitySlope_hasDerivAt scale hx))
  convert h using 1
  · rfl
  · unfold rampCurvature
    ring

theorem rampCurvature_bound {scale T x : ℝ} (hx0 : 0 < x) (hl : 15 ≤ log x)
    (hz : 0 ≤ scale*x) (hz' : scale*x ≤ 1) (hr : 0 ≤ lowerRamp T x)
    (hr' : lowerRamp T x ≤ 1) :
    |rampCurvature T scale x| ≤ (3+68)/(x^3*log x) := by
  obtain ⟨hp,hs,hc⟩ := density_bounds hx0 hl hz hz'
  have hlog : 0 < log x := by linarith
  have h1 : |-(10/x^2)*polynomialKernel profilePolynomial 1 1 scale x| ≤
      (10/x^2)*((4/27)/(x*log x)) := by
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 10/x^2)]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have h2 : |(20/x)*densitySlope scale x| ≤ (20/x)*(3.3/(x^2*log x)) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 20/x)]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have h3 : |lowerRamp T x*densityCurvature scale x| ≤ 3/(x^3*log x) := by
    rw [abs_mul, abs_of_nonneg hr]
    simpa only [one_mul] using mul_le_mul hr' hc (abs_nonneg _) zero_le_one
  unfold rampCurvature
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add h1 h2) h3).trans
  field_simp [hx0,hlog]
  <;> nlinarith [pow_pos hx0 3]

theorem ramp_start_slope {T V : ℝ} (hT : 15 ≤ T) (hV : T ≤ V) :
    |rampSlope T (exp (-V)) (exp T)| ≤ (10*(4/27))/((exp T)^2*T) := by
  have hp := exp_pos T
  have hl : 15 ≤ log (exp T) := by simpa only [log_exp] using hT
  have hz : exp (-V)*exp T ≤ 1 := by rw [←exp_add]; exact exp_le_one_iff.mpr (by linarith)
  have h := (density_bounds hp hl (mul_pos (exp_pos _) hp).le hz).1
  rw [log_exp] at h
  simp only [rampSlope,lowerRamp,log_exp,sub_self,mul_zero,zero_mul,add_zero,abs_mul,
    abs_of_pos (div_pos (by norm_num : (0:ℝ)<10) hp)]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 10/exp T)).trans_eq
  ring

theorem ramp_knot_slope {T V : ℝ} (hT : 15 ≤ T) (hV : T ≤ V) :
    let b := min (T+0.1) V
    |densitySlope (exp (-V)) (exp b) - rampSlope T (exp (-V)) (exp b)| ≤
      (10*(4/27)+1)/((exp b)^2*b) := by
  dsimp only
  have hT0 : 0 < T := by linarith
  by_cases hv : T+0.1 ≤ V
  · rw [min_eq_left hv]
    let b := T+0.1
    have hb : 0 < b := by dsimp [b]; linarith
    have hz : exp (-V)*exp b ≤ 1 := by rw [←exp_add]; exact exp_le_one_iff.mpr (by dsimp [b]; linarith)
    have hl : 15 ≤ log (exp b) := by rw [log_exp]; dsimp [b]; linarith
    have h := (density_bounds (exp_pos b) hl (mul_pos (exp_pos _) (exp_pos _)).le hz).1
    rw [log_exp] at h
    have hr : lowerRamp T (exp b) = 1 := by unfold lowerRamp b; rw [log_exp]; ring
    change |densitySlope _ (exp b)-rampSlope T _ (exp b)| ≤ _
    rw [rampSlope,hr,one_mul,show ∀ a b : ℝ, a-(b+a) = -b by intros; ring,abs_neg,abs_mul,
      abs_of_pos (div_pos (by norm_num : (0:ℝ)<10) (exp_pos b))]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity : 0≤10/exp b)
      _ = (10*(4/27))/((exp b)^2*b) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [min_eq_right (le_of_not_ge hv)]
    have hV0 := hT0.trans_le hV
    obtain ⟨hp,hs⟩ := density_endpoint V hV0
    have hr : |1-lowerRamp T (exp V)| ≤ 1 := by
      rw [abs_le]; unfold lowerRamp; rw [log_exp]; constructor <;> linarith
    rw [rampSlope,hp,mul_zero,zero_add,show ∀ a b : ℝ, b-a*b = (1-a)*b by intros; ring,abs_mul]
    apply (mul_le_mul hr hs (abs_nonneg _) zero_le_one).trans
    rw [one_mul]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end
end ChenSections.LongWindows
