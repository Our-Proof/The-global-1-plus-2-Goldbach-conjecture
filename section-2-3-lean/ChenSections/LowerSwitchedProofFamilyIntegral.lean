import ChenSections.LowerSwitchedProofCharacterBound
import ChenSections.LowerSwitchedProofShort
import ChenSections.LowerSwitchedProofMellinMoments

namespace ChenSections.LowerSwitchedProofFamilyIntegral

open LowerSwitchedProof LowerSwitchedProofMellin LowerSwitchedProofFactorization
open LowerSwitchedProofShort LowerSwitchedProofCharacterBound LowerSwitchedProofMellinMoments
open PrimitiveCharacters MeasureTheory
open scoped BigOperators Classical
noncomputable section

private theorem continuous_short {f : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) (a b : ℝ) :
    Continuous (shortColumn N χ a b) :=
  continuous_column_on_line _ _ (fun n hn => (Finset.mem_filter.mp hn).2.1.pos)

private theorem continuous_long {f : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) (a : ℝ) :
    Continuous (longColumn N χ a) :=
  continuous_column_on_line _ _ (fun n hn => (Finset.mem_filter.mp hn).2.pos)

/-- For an actual primitive family, only the pointwise long-prime bound and
the short-column mean remain to be supplied. The integration and three Mellin
moments are evaluated here. -/
theorem family_bound {f N : ℕ} (hN : 0 < N) (hf : 0 < f)
    (left right a b s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hshort : ∀ v : ℝ, (∑ χ ∈ primitiveFamily f, ‖shortColumn N χ left right v‖)/(f.totient:ℝ) ≤ s)
    (hlong : ∀ χ ∈ primitiveFamily f, ∀ v : ℝ, ‖longColumn N χ left v‖ ≤ a+b*Real.log (4+|v|)) :
    (∑ χ ∈ primitiveFamily f, ‖primeIntegral N χ left right‖) ≤
      Real.sqrt (N:ℝ)*((f.totient:ℝ)*s)*(0.255*a^2+1.022*a*b+1.15*b^2) := by
  let F := fun (χ : DirichletCharacter ℂ f) (v : ℝ) =>
    ‖transform (critical v)‖*‖shortColumn N χ left right v‖*‖longColumn N χ left v‖^2
  let budget := (f.totient:ℝ)*s
  have hB : 0 ≤ budget := mul_nonneg (Nat.cast_nonneg _) hs
  have hφ : 0 < (f.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hf
  have hF χ v : 0 ≤ F χ v := by dsimp [F]; positivity
  have hsum (v : ℝ) : (∑ χ ∈ primitiveFamily f, F χ v) ≤ budget*squareMajorant a b v := by
    let u := a+b*Real.log (4+|v|)
    have hχ (χ) (hχ : χ ∈ primitiveFamily f) : F χ v ≤
        SharedMoments.mellinAbs v * ‖shortColumn N χ left right v‖ * u^2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right (critical_kernel _) (norm_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg _) (hlong χ hχ v) 2) (sq_nonneg _)
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hshort' := (div_le_iff₀ hφ).mp (hshort v)
    have he : (∑ χ ∈ primitiveFamily f, SharedMoments.mellinAbs v * ‖shortColumn N χ left right v‖ * u^2) =
      (SharedMoments.mellinAbs v*u^2)*(∑ χ ∈ primitiveFamily f, ‖shortColumn N χ left right v‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    have hs' := Finset.sum_le_sum hχ
    rw [he] at hs'
    refine hs'.trans ((mul_le_mul_of_nonneg_left hshort' (mul_nonneg (norm_nonneg _) (sq_nonneg _))).trans_eq ?_)
    change (SharedMoments.mellinAbs v*u^2)*(s*(f.totient:ℝ)) =
      ((f.totient:ℝ)*s)*(SharedMoments.mellinAbs v*u^2)
    ring
  have hI : Integrable (fun v => budget*squareMajorant a b v) := (integrable_square a b).const_mul budget
  have hint (χ) (hχ : χ ∈ primitiveFamily f) : Integrable (F χ) := by
    have hc : Continuous (F χ) := (continuous_transform_on_line.norm.mul (continuous_short N χ left right).norm).mul
      ((continuous_long N χ left).norm.pow 2)
    apply hI.mono' hc.aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_of_nonneg (hF χ v)]
    exact (Finset.single_le_sum (fun χ _ => hF χ v) hχ).trans (hsum v)
  have hintsum := integral_finsetSum (primitiveFamily f) hint
  have hi := integral_mono_of_nonneg (Filter.Eventually.of_forall
    (fun v => Finset.sum_nonneg (fun χ _ => hF χ v))) hI (Filter.Eventually.of_forall hsum)
  rw [hintsum,integral_const_mul] at hi
  have hpos : 0 ≤ (1/(2*Real.pi))*Real.sqrt (N:ℝ) := by positivity
  have hmid := mul_le_mul_of_nonneg_left hi hpos
  have hp := Finset.sum_le_sum (s:=primitiveFamily f) (fun χ _ => norm_primeIntegral hN χ left right)
  rw [←Finset.mul_sum] at hp
  change _ ≤ (1/(2*Real.pi))*Real.sqrt (N:ℝ) * (∑ χ ∈ primitiveFamily f, ∫ v : ℝ, F χ v) at hp
  have hsq := mul_le_mul_of_nonneg_left (integrated_square ha hb)
    (mul_nonneg (Real.sqrt_nonneg (N:ℝ)) hB)
  refine (hp.trans hmid).trans ?_
  change _ ≤ Real.sqrt (N:ℝ)*budget*_
  calc
    _ = Real.sqrt (N:ℝ)*budget*((∫ v : ℝ, squareMajorant a b v)/(2*Real.pi)) := by ring
    _ ≤ _ := hsq

end
end ChenSections.LowerSwitchedProofFamilyIntegral
