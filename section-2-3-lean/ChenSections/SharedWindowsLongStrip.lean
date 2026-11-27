import ChenSections.SharedWindowsLongUniform

namespace ChenSections.LongWindows

open Real Set Finset MeasureTheory Filter
noncomputable section

theorem positiveProfile_integral :
    Integrable positiveProfile ∧ (∫ v : ℝ, positiveProfile v) = 2218/13545 := by
  have h : (∫ v in Ioi (0:ℝ), profile v) = 2218/13545 := LowerSwitch.principalKernel_integral
  have hi : IntegrableOn profile (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at h
    norm_num at h
  have he : positiveProfile = (Ioi (0:ℝ)).indicator profile := by
    ext v
    by_cases hv : 0 < v
    · simp [positiveProfile,Set.indicator,hv,max_eq_left hv.le]
    · simp [Set.indicator,hv,positiveProfile_zero (le_of_not_gt hv)]
  rw [he]
  exact ⟨(integrable_indicator_iff measurableSet_Ioi).mpr hi,(integral_indicator measurableSet_Ioi).trans h⟩

theorem profile_slice_mass (A a b : ℝ) (hab : a ≤ b) :
    (∫ v in a..b, positiveProfile (A-v)) ≤ 1/6 := by
  rw [intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_of_le (sub_le_sub_left hab A)]
  have h := setIntegral_le_integral (s := Ioc (A-b) (A-a)) positiveProfile_integral.1
    (Filter.Eventually.of_forall positiveProfile_nonneg)
  rw [positiveProfile_integral.2] at h
  exact h.trans (by norm_num)

theorem density_slice_mass (A a b : ℝ) (ha : 15.0875 ≤ a) (hab : a ≤ b) :
    (∫ v in a..b, longDensity v*positiveProfile (A-v)) ≤ (1/15.0875)*(1/6) := by
  have ha0 : 0 < a := by linarith
  have hc : ContinuousOn (fun v => positiveProfile (A-v)) (Set.Icc a b) :=
    (positiveProfile_continuous.comp (continuous_const.sub continuous_id)).continuousOn
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hab
    (((longDensity_cont ha0).mul hc).intervalIntegrable_of_Icc hab)
    ((continuousOn_const.mul hc).intervalIntegrable_of_Icc hab)
    (fun v (hv : v ∈ Set.Icc a b) => mul_le_mul_of_nonneg_right
      (show longDensity v ≤ 1/15.0875 from
        div_le_div₀ zero_le_one (clippedRamp_bounds _ _).2 (by norm_num) (ha.trans hv.1))
      (positiveProfile_nonneg _))
  change _ ≤ ∫ v in a..b, (1/15.0875)*positiveProfile (A-v) at hi
  rw [intervalIntegral.integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (profile_slice_mass A a b hab) (by norm_num))

theorem ramp_strip_mass : (∫ u in (15.0875:ℝ)..(243/16:ℝ), longDensity u) ≤ 0.05/15.0875 := by
  let T : ℝ := 15.0875
  let Y : ℝ := 243/16
  have hTY : T ≤ Y := by norm_num [T,Y]
  have hT : 0<T := by norm_num [T]
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hTY ((longDensity_cont hT).intervalIntegrable_of_Icc hTY)
    (show IntervalIntegrable (fun u : ℝ => (10/T)*(u-T)) volume T Y from
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    (fun u (hu : u ∈ Set.Icc T Y) => by
      have hr : clippedRamp T u = 10*(u-T) := by
        unfold clippedRamp
        rw [max_eq_right (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.1)),
          min_eq_right (by have h := hu.2; dsimp [Y,T] at *; linarith)]
      change clippedRamp T u/u ≤ _
      rw [hr,show (10/T)*(u-T) = 10*(u-T)/T by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.1)) hT hu.1)
  have hir : IntervalIntegrable (fun x : ℝ => x) volume T Y := continuous_id.intervalIntegrable T Y
  have hic : IntervalIntegrable (fun _ : ℝ => T) volume T Y := intervalIntegrable_const
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hir hic,
    integral_id,intervalIntegral.integral_const] at hi
  convert hi using 1
  norm_num [T,Y]

end
end ChenSections.LongWindows
