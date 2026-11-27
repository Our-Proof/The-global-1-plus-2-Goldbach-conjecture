import ChenSections.SharedWindowsLongKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ChenSections.LongWindows

open Real Set MeasureTheory
noncomputable section

theorem power_half_endpoint (u : ℝ) :
    (exp u)^(-1/2:ℝ) = exp (-u/2) := by
  rw [rpow_def_of_pos (exp_pos _),log_exp]
  congr 1; ring

theorem curvature_integral_bound {T u v A : ℝ} (hT : 0 < T) (hu : T ≤ u) (hv : u ≤ v)
    (hA : 0 ≤ A) (E D : ℝ → ℝ) (he : ContinuousOn E (Set.Icc (exp u) (exp v)))
    (hd : ContinuousOn D (Set.Icc (exp u) (exp v)))
    (hE : ∀ x ∈ Set.Icc (exp u) (exp v), |E x| ≤ 0.047*x^(3/2:ℝ))
    (hD : ∀ x ∈ Set.Icc (exp u) (exp v), |D x| ≤ A/(x^3*log x)) :
    (∫ x in exp u..exp v, E x*D x) ≤
      0.047*A/T * (2*(exp (-u/2)-exp (-v/2))) := by
  have huv := exp_le_exp.mpr hv
  have hpos (x : ℝ) (hx : x ∈ Set.Icc (exp u) (exp v)) := (exp_pos u).trans_le hx.1
  have hi : IntervalIntegrable (fun x : ℝ => (0.047*A/T)*x^(-3/2:ℝ)) volume (exp u) (exp v) := by
    apply ContinuousOn.intervalIntegrable_of_Icc huv
    apply continuousOn_const.mul
    fun_prop (disch := intro x hx; exact (hpos x hx).ne')
  have h := intervalIntegral.integral_mono_on (μ:=volume) huv ((he.mul hd).intervalIntegrable_of_Icc huv)
    hi (fun x hx => by
      have hp := hpos x hx
      have hl : T ≤ log x := hu.trans (by simpa only [log_exp] using log_le_log (exp_pos u) hx.1)
      calc
        E x*D x ≤ |E x| * |D x| := by simpa only [abs_mul] using le_abs_self (E x * D x)
        _ ≤ (0.047*x^(3/2:ℝ))*(A/(x^3*log x)) := mul_le_mul (hE x hx) (hD x hx)
          (abs_nonneg _) (by positivity)
        _ = (0.047*A/log x)* (x^(3/2:ℝ)/x^3) := by ring
        _ = (0.047*A/log x)*x^(-3/2:ℝ) := by
          rw [← Real.rpow_natCast x 3,← Real.rpow_sub hp]
          norm_num
        _ ≤ (0.047*A/T)*x^(-3/2:ℝ) := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) hT hl) (rpow_nonneg hp.le _))
  change (∫ x in exp u..exp v, E x*D x) ≤
    ∫ x in exp u..exp v, (0.047*A/T)*x^(-3/2:ℝ) at h
  have hn : (0:ℝ) ∉ Set.uIcc (exp u) (exp v) := by
    rw [Set.uIcc_of_le huv]
    exact fun hx => (not_le_of_gt (exp_pos u)) hx.1
  rw [intervalIntegral.integral_const_mul, integral_rpow (a:=exp u) (b:=exp v) (r:=(-3/2:ℝ))
    (Or.inr ⟨by norm_num,hn⟩),show (-3/2:ℝ)+1 = -1/2 by norm_num,
    power_half_endpoint,power_half_endpoint] at h
  convert h using 1
  ring

theorem short_power_integral {T b : ℝ} (hb : b ≤ T+0.1) :
    2*(exp (-T/2) - exp (-b/2)) ≤ 0.1*exp (-T/2) := by
  have h := add_one_le_exp ((T-b)/2)
  have h' := mul_le_mul_of_nonneg_left h (exp_pos (-T/2)).le
  rw [←exp_add,show -T/2+(T-b)/2= -b/2 by ring] at h'
  have h'' := mul_le_mul_of_nonneg_left hb (exp_pos (-T/2)).le
  nlinarith only [h',h'']

theorem endpoint_error_bound {T u A E D : ℝ} (hT : 0 < T) (hu : T ≤ u) (hA : 0 ≤ A)
    (hE : |E| ≤ 0.047*(exp u)^(3/2:ℝ)) (hD : |D| ≤ A/((exp u)^2 * u)) :
    |E*D| ≤ 0.047/T*exp (-T/2)*A := by
  have hp := exp_pos u
  have hmono : exp (-u/2) ≤ exp (-T/2) := exp_le_exp.mpr (by linarith)
  rw [abs_mul]
  calc
    _ ≤ (0.047*(exp u)^(3/2:ℝ))*(A/((exp u)^2*u)) := mul_le_mul hE hD (abs_nonneg _) (by positivity)
    _ = (0.047*A/u)*((exp u)^(3/2:ℝ)/(exp u)^2) := by ring
    _ = (0.047*A/u)*exp (-u/2) := by
      rw [←Real.rpow_natCast (exp u) 2,←Real.rpow_sub hp,show (3/2:ℝ)-(2:ℕ) = -1/2 by norm_num,
        power_half_endpoint]
    _ ≤ (0.047*A/T)*exp (-T/2) := mul_le_mul (div_le_div_of_nonneg_left (by positivity) hT hu)
      hmono (exp_pos _).le (by positivity)
    _ = _ := by ring

theorem ramp_numeric_budget :
    (0.047 / 15.0875)*exp (-15.0875/2)*(2 + 6 + 6.8 + 20*(4/27)) ≤ 0.000030 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 15.0875/2) 16
  have hlow : (1850:ℝ) ≤ exp (15.0875/2) := by
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [show (-15.0875:ℝ)/2 = -(15.0875/2) by ring,exp_neg]
  have hi := inv_anti₀ (by norm_num : (0:ℝ)<1850) hlow
  linarith only [hi]

theorem final_ramp_budget :
    (0.161334:ℝ) + 0.00536802 + (3*43/2)*1.123*(0.5+0.5)*0.000030 < 0.169081 := by norm_num

end
end ChenSections.LongWindows
