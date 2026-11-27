import ChenSections.LowerSwitchedProofEnvelopeIntegrals

/-! Integrals of min(c/v,d/v²) and its logarithmic first moment, split at the
actual crossing d/c. Bounds are uniform in every upper truncation past d/c. -/

namespace ChenSections.LowerSwitchedProofEnvelopeTails
open LowerSwitchedProofLongNumerics LowerSwitchedProofEnvelopeIntegrals
open Real Set MeasureTheory
open scoped Interval
noncomputable section

def branch (c d t : ℝ) := min (c/t) (d/t^2)

theorem tail_costs {T c d R : ℝ} (hT : 0 < T) (hc : 0 < c) (hd : 0 < d)
    (hlo : T ≤ d/c) (hR : d/c ≤ R) :
    (∫ t in T..R, branch c d t) ≤ tailIntegral T c d ∧
    (∫ t in T..R, branch c d t*log (t/T)) ≤ tailLogIntegral T c d := by
  let y := d/c
  have hy : 0 < y := div_pos hd hc
  have hyT : T ≤ y := hlo
  have hyR : y ≤ R := hR
  have hRp := hy.trans_le hyR
  have hfun (t : ℝ) (ht : 0 < t) : ContinuousAt (branch c d) t := by
    unfold branch; fun_prop (disch := positivity)
  have hlog (t : ℝ) (ht : 0 < t) : ContinuousAt (fun t : ℝ => log (t/T)) t := by
    fun_prop (disch := positivity)
  have hpart (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable (branch c d) volume a b ∧ IntervalIntegrable (fun t => branch c d t*log (t/T)) volume a b := by
    have hcB : ContinuousOn (branch c d) (Set.Icc a b) := fun t ht => (hfun t (ha.trans_le ht.1)).continuousWithinAt
    have hcL : ContinuousOn (fun t => log (t/T)) (Set.Icc a b) := fun t ht => (hlog t (ha.trans_le ht.1)).continuousWithinAt
    exact ⟨hcB.intervalIntegrable_of_Icc hab,(hcB.mul hcL).intervalIntegrable_of_Icc hab⟩
  have hL (t) (ht : t ∈ Set.uIcc T y) : branch c d t = c/t := by
    rw [Set.uIcc_of_le hyT] at ht
    have hp := hT.trans_le ht.1
    have hd' := (le_div_iff₀ hc).mp ht.2
    apply min_eq_left
    rw [div_le_div_iff₀ hp (sq_pos_of_pos hp)]
    nlinarith only [mul_le_mul_of_nonneg_right hd' hp.le]
  have hU (t) (ht : t ∈ Set.uIcc y R) : branch c d t = d/t^2 := by
    rw [Set.uIcc_of_le hyR] at ht
    have hp := hy.trans_le ht.1
    have hd' := (div_le_iff₀ hc).mp ht.1
    apply min_eq_right
    rw [div_le_div_iff₀ (sq_pos_of_pos hp) hp]
    nlinarith only [mul_le_mul_of_nonneg_right hd' hp.le]
  have h₁ := four_integrals hT hT hyT
  have h₂ := four_integrals hT hy hyR
  have hcy : d/y = c := by dsimp [y]; field_simp
  have he : log (y/T) = log (d/(c*T)) := by congr 1; dsimp [y]; ring
  have hly : 0 ≤ log (y/T) := log_nonneg ((one_le_div hT).mpr hyT)
  have hlr : 0 ≤ log (R/T) := log_nonneg ((one_le_div hT).mpr (hyT.trans hyR))
  constructor
  · rw [←intervalIntegral.integral_add_adjacent_intervals (hpart T y hT hyT).1 (hpart y R hy hyR).1,
      intervalIntegral.integral_congr hL,intervalIntegral.integral_congr hU]
    have e₁ : (∫ t in T..y, c/t) = c*(∫ t in T..y, 1/t) := by
      rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro t _; ring
    have e₂ : (∫ t in y..R, d/t^2) = d*(∫ t in y..R, 1/t^2) := by
      rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro t _; ring
    rw [e₁,e₂,h₁.1,h₂.2.1,tailIntegral,←he]
    rw [mul_sub,show d*(1/y) = c by simpa only [mul_one_div] using hcy]
    have hn : 0 ≤ d*(1/R) := mul_nonneg hd.le (by positivity)
    linarith only [hn]
  · rw [←intervalIntegral.integral_add_adjacent_intervals (hpart T y hT hyT).2 (hpart y R hy hyR).2]
    have e₁ : (∫ t in T..y, branch c d t*log (t/T)) = c*(∫ t in T..y, log (t/T)/t) := by
      rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro t ht; dsimp only; rw [hL t ht]; ring
    have e₂ : (∫ t in y..R, branch c d t*log (t/T)) = d*(∫ t in y..R, log (t/T)/t^2) := by
      rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro t ht; dsimp only; rw [hU t ht]; ring
    rw [e₁,e₂,h₁.2.2.1,h₂.2.2.2,div_self hT.ne',log_one,tailLogIntegral,←he]
    have hn := mul_nonneg hd.le (div_nonneg (show 0 ≤ 1+log (R/T) by linarith) hRp.le)
    have hk : d*((1+log (y/T))/y) = c*(1+log (y/T)) := by rw [←hcy]; ring
    linarith only [hk,hn]

end
end ChenSections.LowerSwitchedProofEnvelopeTails
