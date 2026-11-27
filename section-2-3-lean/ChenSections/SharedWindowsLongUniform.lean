import ChenSections.SharedWindowsLongCoordinates
import ChenSections.SharedWindowsLongMass

namespace ChenSections.LongWindows

open Real Set Finset MeasureTheory ChenSections.UpperSupportProof
noncomputable section

def positiveProfile (v : ℝ) := profile (max v 0)
def longDensity (u : ℝ) := clippedRamp 15.0875 u/u

theorem positiveProfile_continuous : Continuous positiveProfile :=
  profile_continuous.comp (continuous_id.max continuous_const)

theorem positiveProfile_nonneg (v : ℝ) : 0 ≤ positiveProfile v :=
  (profile_bounds (le_max_right _ _)).1

theorem positiveProfile_zero {v : ℝ} (hv : v ≤ 0) : positiveProfile v = 0 := by
  simpa only [positiveProfile,max_eq_right hv] using profile_zero_at_left

theorem longDensity_cont {a b : ℝ} (ha : 0 < a) : ContinuousOn longDensity (Set.Icc a b) := by
  unfold longDensity
  apply ContinuousOn.div _ continuousOn_id (fun x hx => (ha.trans_le hx.1).ne')
  unfold clippedRamp; fun_prop

theorem longDensity_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ longDensity u :=
  div_nonneg (clippedRamp_bounds _ _).1 hu

theorem longDensity_mass : (∫ u in 15.0875..24, longDensity u) ≤ 0.5 := by
  have ht : (15.0875:ℝ) ≤ 24 := by norm_num
  have ht0 : (0:ℝ) < 15.0875 := by norm_num
  have h := intervalIntegral.integral_mono_on (μ:=volume) ht
    ((longDensity_cont ht0).intervalIntegrable_of_Icc ht)
    ((continuousOn_const.div continuousOn_id (fun x hx => (ht0.trans_le hx.1).ne')).intervalIntegrable_of_Icc ht)
    (fun x hx => div_le_div_of_nonneg_right (clippedRamp_bounds 15.0875 x).2 (ht0.trans_le hx.1).le)
  change _ ≤ (∫ x in (15.0875:ℝ)..24, 1/x) at h
  have hn : (0:ℝ) ∉ Set.uIcc 15.0875 24 := by norm_num
  rw [integral_one_div hn] at h
  exact h.trans (continuous_long_mass.trans (by norm_num))

theorem uniform_prime_column (hpsi : IntegratedPsiBound) {V : ℝ} (hV : V ≤ 24)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 15.0875 ≤ log p ∧ log p < 24) :
    (∑ p ∈ s, clippedRamp 15.0875 (log p)*positiveProfile (V-log p)/(p:ℝ)) ≤
      (∫ u in 15.0875..24, longDensity u*positiveProfile (V-u)) + 0.000030 := by
  classical
  let T : ℝ := 15.0875
  have ht0 : 0 < T := by norm_num [T]
  have ht24 : T ≤ 24 := by norm_num [T]
  have hzero (a : ℝ) (ha : V ≤ a) (ha' : a ≤ 24) :
      (∫ u in a..24, longDensity u*positiveProfile (V-u)) = 0 := by
    rw [←intervalIntegral.integral_zero (a:=a) (b:=24) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ha'] at hu
    dsimp only
    rw [positiveProfile_zero (sub_nonpos.mpr (ha.trans hu.1)),mul_zero]
  by_cases hTV : T ≤ V
  · let selected := s.filter fun p : ℕ => log p < V
    have h := prime_column_bound hpsi hTV selected (fun p hp =>
      ⟨(hs p (mem_filter.mp hp).1).1,(hs p (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩)
    have hs' : (∑ p ∈ s, clippedRamp T (log p)*positiveProfile (V-log p)/(p:ℝ)) =
        ∑ p ∈ selected, clippedRamp T (log p)*profile (V-log p)/(p:ℝ) := by
      dsimp [selected]
      rw [Finset.sum_filter]
      apply sum_congr rfl; intro p hp
      split_ifs with hp'
      · rw [positiveProfile,max_eq_left (by linarith)]
      · rw [positiveProfile_zero (by linarith),mul_zero,zero_div]
    have hi {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b) :
        IntervalIntegrable (fun u => longDensity u*positiveProfile (V-u)) volume a b :=
      ((longDensity_cont (ht0.trans_le ha)).mul
        (positiveProfile_continuous.comp (continuous_const.sub continuous_id)).continuousOn).intervalIntegrable_of_Icc hab
    have hint : (∫ u in T..24, longDensity u*positiveProfile (V-u)) =
        ∫ u in T..V, clippedRamp T u*profile (V-u)/u := by
      rw [←intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hTV) (hi hTV hV),
        hzero V le_rfl hV,add_zero]
      apply intervalIntegral.integral_congr; intro u hu
      rw [Set.uIcc_of_le hTV] at hu
      dsimp only
      rw [positiveProfile,max_eq_left (sub_nonneg.mpr hu.2)]
      unfold longDensity T; ring
    rw [hs',hint]
    exact h
  · have hVT := le_of_not_ge hTV
    rw [hzero T hVT ht24,zero_add]
    apply le_trans (le_of_eq (Finset.sum_eq_zero (fun p hp => ?_))) (by norm_num : (0:ℝ) ≤ 0.000030)
    rw [positiveProfile_zero (sub_nonpos.mpr (hVT.trans (hs p hp).2.1)),mul_zero,zero_div]

end
end ChenSections.LongWindows
