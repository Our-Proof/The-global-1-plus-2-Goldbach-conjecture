import ChenSections.LowerSwitchedProofFourierEnvelope
import ChenSections.LowerSwitchedProofFourierMass
import ChenSections.LowerSwitchedProofEnvelopeTails

/-! A decreasing integrable majorant of the true transformed window. Its
constant central portion uses the same fixed splitting points as the numeric
certificate. -/

namespace ChenSections.LowerSwitchedProofMajorant
open LowerSwitchedProofFourierEnvelope LowerSwitchedProofFourierMass LowerSwitchedProofFourierPieces
open LowerSwitchedProofLongNumerics LowerSwitchedProofEnvelopeTails
open MeasureTheory Set
open scoped Interval
noncomputable section

def envelope (l T x : ℝ) := if x < T then massCap l else min (massCap l)
  (branch risingMass risingDecay x+branch (fallingMass l) (fallingDecay l) x+
    branch (plateauMass l) plateauDecay x)

private theorem coefficients {l : ℝ} (hB : 243/16 ≤ plateauEnd l) :
    0 ≤ massCap l ∧ 0 ≤ risingMass ∧ 0 ≤ fallingMass l ∧ 0 ≤ plateauMass l ∧
    0 ≤ risingDecay ∧ 0 ≤ fallingDecay l ∧ 0 ≤ plateauDecay := by
  have hp : 0 < plateauEnd l := by linarith
  have hl := Real.log_nonneg ((one_le_div (by norm_num : (0:ℝ)<243/16)).mpr hB)
  have hm := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<243/16) hB
  exact ⟨by unfold massCap; positivity, by norm_num [risingMass], by unfold fallingMass; positivity,
    sub_nonneg.mpr hm,by norm_num [risingDecay],by unfold fallingDecay; positivity,by norm_num [plateauDecay]⟩

private theorem branch_decreases {c d x y : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 < x) (hxy : x ≤ y) :
    branch c d y ≤ branch c d x := min_le_min (div_le_div_of_nonneg_left hc hx hxy)
      (div_le_div_of_nonneg_left hd (sq_pos_of_pos hx) (pow_le_pow_left₀ hx.le hxy 2))

theorem antitone {l T : ℝ} (hB : 243/16 ≤ plateauEnd l) (hT : 0 < T) : Antitone (envelope l T) := by
  obtain ⟨_,hc₁,hc₂,hc₃,hd₁,hd₂,hd₃⟩ := coefficients hB
  intro x y hxy
  unfold envelope
  by_cases hy : y < T
  · simp [hy,hxy.trans_lt hy]
  rw [if_neg hy]
  by_cases hx : x < T
  · rw [if_pos hx]; exact min_le_left _ _
  rw [if_neg hx]
  have hp := hT.trans_le (le_of_not_gt hx)
  exact min_le_min le_rfl (add_le_add (add_le_add (branch_decreases hc₁ hd₁ hp hxy)
    (branch_decreases hc₂ hd₂ hp hxy)) (branch_decreases hc₃ hd₃ hp hxy))

theorem envelope_nonnegative {l T : ℝ} (hB : 243/16 ≤ plateauEnd l) (hT : 0 < T) (x : ℝ) : 0 ≤ envelope l T x := by
  obtain ⟨hH,hc₁,hc₂,hc₃,hd₁,hd₂,hd₃⟩ := coefficients hB
  unfold envelope
  split
  · exact hH
  next hx =>
    have hpos := hT.trans_le (le_of_not_gt hx)
    apply le_min hH
    unfold branch
    exact add_nonneg (add_nonneg (le_min (div_nonneg hc₁ hpos.le) (div_nonneg hd₁ (sq_nonneg _)))
      (le_min (div_nonneg hc₂ hpos.le) (div_nonneg hd₂ (sq_nonneg _))))
      (le_min (div_nonneg hc₃ hpos.le) (div_nonneg hd₃ (sq_nonneg _)))

theorem dominates {l T : ℝ} (hB : 243/16 ≤ plateauEnd l) (hT : 0 < T) (v : ℝ) :
    ‖transform l v‖ ≤ envelope l T |v| := by
  unfold envelope
  split
  · exact transform_mass hB v
  next h =>
    have hv := hT.trans_le (le_of_not_gt h)
    refine le_min (transform_mass hB v) ((frequency_bound hB (abs_pos.mp hv)).trans_eq ?_)
    unfold branch
    simp only [add_div,←min_div_div_right hv.le,div_div,←sq]

end
end ChenSections.LowerSwitchedProofMajorant
