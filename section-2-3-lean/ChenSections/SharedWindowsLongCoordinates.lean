import ChenSections.SharedWindowsLongColumn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace ChenSections.LongWindows

open Real Set Finset MeasureTheory ChenSections.UpperSupportProof
noncomputable section

def clippedRamp (T u : ℝ) := min 1 (max 0 (10*(u-T)))

theorem clippedRamp_bounds (T u : ℝ) : 0 ≤ clippedRamp T u ∧ clippedRamp T u ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem profile_continuous : Continuous profile := by
  simp_rw [funext profile_eq]
  fun_prop

private theorem exp_substitution (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x in exp a..exp b, f x) = ∫ u in a..b, f (exp u)*exp u :=
  (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg continuous_exp.continuousOn
    (fun u _ => hasDerivAt_exp u) (fun u _ => (exp_pos u).le)).symm

theorem base_log_formula (V u : ℝ) :
    polynomialKernel profilePolynomial 1 1 (exp (-V)) (exp u) * exp u = profile (V-u)/u := by
  rw [profile_eq]
  simp only [polynomialKernel,pow_one,log_exp,←exp_add,show -V+u= -(V-u) by ring]
  field_simp [(exp_pos u).ne']

private theorem low_clip {T b u : ℝ} (hT : T ≤ u) (hb : u ≤ b) (hb' : b ≤ T+0.1) :
    clippedRamp T u = 10*(u-T) := by
  unfold clippedRamp
  rw [max_eq_right (by linarith),min_eq_right (by linarith)]

private theorem high_clip {T V u : ℝ} (hb : min (T+0.1) V ≤ u) (hu : u ≤ V) :
    profile (V-u) = clippedRamp T u * profile (V-u) := by
  rcases le_total (T+0.1) V with h | h
  · rw [min_eq_left h] at hb
    have hr : clippedRamp T u = 1 := min_eq_left ((show 1 ≤ 10*(u-T) by linarith).trans (le_max_right _ _))
    rw [hr,one_mul]
  · rw [min_eq_right h] at hb
    rw [le_antisymm hu hb,sub_self,profile_zero_at_left,mul_zero]

theorem column_log_coordinates {T V : ℝ} (hT : 0 < T) (hV : T ≤ V) :
    columnIntegral T V = ∫ u in T..V, clippedRamp T u * profile (V-u)/u := by
  let b := min (T+0.1) V
  have hTb : T ≤ b := le_min (by linarith) hV
  have hbV : b ≤ V := min_le_right _ _
  have hbm : b ≤ T+0.1 := min_le_left _ _
  have hi {a c : ℝ} (hac : a ≤ c) (ha : T ≤ a) :
      IntervalIntegrable (fun u => clippedRamp T u*profile (V-u)/u) volume a c := by
    apply ContinuousOn.intervalIntegrable_of_Icc hac
    apply ContinuousOn.div _ continuousOn_id (fun u hu => (hT.trans_le (ha.trans hu.1)).ne')
    apply ContinuousOn.mul
    · unfold clippedRamp; fun_prop
    · exact (profile_continuous.comp (continuous_const.sub continuous_id)).continuousOn
  unfold columnIntegral
  rw [exp_substitution,exp_substitution,←intervalIntegral.integral_add_adjacent_intervals (hi hTb le_rfl) (hi hbV hTb)]
  apply congrArg₂ (·+·)
  · apply intervalIntegral.integral_congr; intro u hu
    rw [Set.uIcc_of_le hTb] at hu
    dsimp only
    rw [rampKernel,lowerRamp,log_exp,mul_assoc,base_log_formula,low_clip hu.1 hu.2 hbm]
    ring
  · apply intervalIntegral.integral_congr; intro u hu
    rw [Set.uIcc_of_le hbV] at hu
    dsimp only
    rw [base_log_formula]
    exact congrArg (fun z : ℝ => z/u) (high_clip hu.1 hu.2)

theorem columnTest_log_coordinates {T V u : ℝ} (hT : 0 < T) (htu : T ≤ u) (huv : u ≤ V) :
    u * columnTest T V (exp u) = clippedRamp T u * profile (V-u) / exp u := by
  have hu := hT.trans_le htu
  have ha := exp_le_exp.mpr htu
  have hc := exp_le_exp.mpr huv
  have hbase := base_log_formula V u
  unfold columnTest twoPiece
  rw [ite_eq_right (not_lt.mpr ha)]
  by_cases hb : u ≤ min (T+0.1) V
  · rw [ite_eq_left (exp_le_exp.mpr hb),rampKernel,lowerRamp,log_exp,low_clip htu hb (min_le_left _ _)]
    field_simp [hu.ne',(exp_pos u).ne'] at hbase ⊢
    rw [←hbase]
  · rw [ite_eq_right (fun h => hb (exp_le_exp.mp h)),ite_eq_left hc,←high_clip (le_of_not_ge hb) huv]
    field_simp [hu.ne',(exp_pos u).ne'] at hbase ⊢
    linear_combination hbase

theorem prime_column_bound (hpsi : IntegratedPsiBound) {V : ℝ} (hV : 15.0875 ≤ V)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 15.0875 ≤ log p ∧ log p < V) :
    (∑ p ∈ s, clippedRamp 15.0875 (log p)*profile (V-log p)/(p:ℝ)) ≤
      (∫ u in 15.0875..V, clippedRamp 15.0875 u*profile (V-u)/u) + 0.000030 := by
  have hp0 (p : ℕ) (hp : p ∈ s) : 0 < (p:ℝ) := by exact_mod_cast (hs p hp).1.pos
  have h := prime_ramped_column hpsi hV s (fun p hp =>
    ⟨(hs p hp).1,by simpa only [exp_log (hp0 p hp)] using exp_lt_exp.mpr (hs p hp).2.2⟩)
  rw [column_log_coordinates (by norm_num) hV] at h
  apply le_trans (le_of_eq (Finset.sum_congr rfl (fun p hp => ?_))) h
  simpa only [exp_log (hp0 p hp)] using (columnTest_log_coordinates (by norm_num : (0:ℝ)<15.0875)
    (hs p hp).2.1 (hs p hp).2.2.le).symm

end
end ChenSections.LongWindows
