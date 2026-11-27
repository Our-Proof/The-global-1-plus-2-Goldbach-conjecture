import ChenSections.LowerSwitchedProofBudget

namespace ChenSections.LowerSwitchedProofNormalization

open LowerSwitchedProof LowerSwitchedProofProjection LowerSwitchedProofFullMoments
open LowerSwitchedProofDeletion LowerSwitchedProofBudget LowerSwitch
open scoped BigOperators Classical
noncomputable section

def fullDensity : ℝ := ∏ p ∈ fullPrimes, localSurvival p

theorem fullDensity_lower : (0.18032:ℝ) ≤ fullDensity := by
  let s : ℚ := ∏ p ∈ fullPrimes, (1-1/((p:ℚ)-1))
  have h : (0.18032:ℚ) ≤ s := by decide +kernel
  have he : fullDensity = (s:ℝ) := by
    unfold fullDensity s localSurvival
    push_cast
    rfl
  rw [he]
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  norm_num at h' ⊢
  exact h'

private theorem normalized_sets (N : ℕ) : Disjoint (omitted N) (sievePrimes N) ∧
    omitted N ∪ sievePrimes N = fullPrimes := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro p hp h
    have hdiv := (Finset.mem_filter.mp hp).2
    rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_filter.mp h).2 hdiv
  · ext p
    simp only [sievePrimes,omitted,retained,fullPrimes,Finset.mem_union,Finset.mem_filter]
    tauto

theorem product_restored (N : ℕ) : normalizationProduct N * Manuscript.lowerProduct N = fullDensity := by
  unfold normalizationProduct fullDensity
  rw [retained_product,←(normalized_sets N).2,Finset.prod_union (normalized_sets N).1]
  rfl

private theorem exp_decrease {a x : ℝ} (ha : 2 ≤ a) (hx : a ≤ x) :
    x * Real.exp (-x/2) ≤ a * Real.exp (-a/2) := by
  have he := Real.add_one_le_exp ((x-a)/2)
  have hpos := Real.exp_pos (-x/2)
  have hlin : x ≤ a*(1+(x-a)/2) := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx)]
  have h := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ a)
  have hs := mul_le_mul_of_nonneg_right (hlin.trans (by simpa [add_comm] using h)) hpos.le
  rw [mul_assoc,←Real.exp_add,show (x-a)/2 + -x/2 = -a/2 by ring] at hs
  exact hs

theorem normalized_prefactor {N : ℕ} (hN : 0 < N) (hlo : 42.83 ≤ Real.log N) :
    (Real.log N/4)*Real.sqrt (N:ℝ) ≤
      0.0000001786 * (((N:ℝ)/6)*Manuscript.lowerProduct N) * normalizationProduct N := by
  have hR : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hR
  have he : Real.exp (-Real.log N/2) = (Real.sqrt (N:ℝ))⁻¹ := by
    rw [show -Real.log (N:ℝ)/2 = -(Real.log N*(1/2)) by ring,Real.exp_neg,
      Real.sqrt_eq_rpow,Real.rpow_def_of_pos hR]
  have hdec := exp_decrease (a:=42.83) (by norm_num) hlo
  rw [he] at hdec
  have hx := first_normalization
  have hfull := fullDensity_lower
  have hbound : (Real.log N)/(Real.sqrt (N:ℝ)) ≤ (0.0000001786*4/6)*fullDensity := by
    rw [div_eq_mul_inv]
    have ha := (div_le_iff₀ (by norm_num : (0:ℝ) < 4*0.18032)).mp hx
    refine hdec.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hfull
      (by norm_num : (0:ℝ) ≤ 0.0000001786*4/6)))
    linarith only [ha]
  have hh := (div_le_iff₀ hs).mp hbound
  have hh' := mul_le_mul_of_nonneg_right hh hs.le
  have hn := Real.sq_sqrt hR.le
  have hp := product_restored N
  rw [←hp] at hh'
  nlinarith only [hh',congrArg (fun x : ℝ => 0.0000001786 * Manuscript.lowerProduct N * normalizationProduct N*x) hn]

end
end ChenSections.LowerSwitchedProofNormalization
