import ChenSections.LowerSwitchedProofPoissonWindow
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The radius-two maximum principle and the positive spectral convolution.
The input on a finite family of zeros is exactly the Poisson density at 7/4. -/

namespace ChenSections.LowerSwitchedProofPoissonConvolution
open LowerSwitchedProofPoissonWindow MeasureTheory Set
open scoped BigOperators Interval
noncomputable section

def shifted (F : ℝ → ℝ) (v : ℝ) := F (max (|v|-2) 0)

theorem dominates_convolution {F : ℝ → ℝ} (hF : Antitone F) (hpos : ∀ v, 0 ≤ F v) (w : ℝ)
    (hi : Integrable (fun v : ℝ => shifted F v*poisson (v-w))) :
    2*F |w| ≤ ∫ v : ℝ, shifted F v*poisson (v-w) := by
  have hab : w-2 ≤ w+2 := by linarith
  have hP : Continuous (fun v : ℝ => poisson (v-w)) := poisson_continuous.comp (continuous_id.sub continuous_const)
  have hlow (v : ℝ) (hv : v ∈ Icc (w-2) (w+2)) : max (|v|-2) 0 ≤ |w| := by
    apply max_le _ (abs_nonneg _)
    have ha := abs_le.mpr (show -(|w|+2) ≤ v ∧ v ≤ |w|+2 from
      ⟨by linarith [neg_abs_le w,hv.1],by linarith [le_abs_self w,hv.2]⟩)
    linarith
  have hmono := intervalIntegral.integral_mono_on (f:=fun v : ℝ => F |w| * poisson (v-w))
    (g:=fun v : ℝ => shifted F v*poisson (v-w)) hab ((hP.const_mul _).intervalIntegrable _ _)
    hi.intervalIntegrable (fun v hv => mul_le_mul_of_nonneg_right (hF (hlow v hv)) (poisson_nonnegative _))
  rw [intervalIntegral.integral_const_mul] at hmono
  have h := (mul_le_mul_of_nonneg_left (translated_mass w) (hpos |w|)).trans hmono
  rw [intervalIntegral.integral_of_le hab] at h
  exact (mul_comm (2:ℝ) (F |w|)) ▸ h.trans (setIntegral_le_integral hi
    (Filter.Eventually.of_forall (fun v => mul_nonneg (hpos _) (poisson_nonnegative _))))

private theorem poisson_upper (t : ℝ) : poisson t ≤ 1 := by
  unfold poisson
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg t]

theorem finite_spectrum {ι : Type*} (s : Finset ι) (m : ι → ℕ) (γ : ι → ℝ)
    {F : ℝ → ℝ} (hF : Antitone F) (hpos : ∀ v, 0 ≤ F v) (hg : Integrable (shifted F))
    (τ A : ℝ)
    (hden : ∀ t, (∑ i ∈ s, (m i:ℝ)*poisson (t-γ i)) ≤ (A+Real.log (4+|t|)+0.2)/2)
    (hlog : Integrable (fun v : ℝ => shifted F v * Real.log (1+|v|/4))) :
    (∑ i ∈ s, (m i:ℝ)*F |γ i-τ|) ≤
      ((A+Real.log (4+|τ|)+0.2)*(∫ v : ℝ, shifted F v)+
       (∫ v : ℝ, shifted F v*Real.log (1+|v|/4)))/4 := by
  let K := fun (i : ι) (v : ℝ) => shifted F v*poisson (v-(γ i-τ))
  have hg0 (v : ℝ) : 0 ≤ shifted F v := hpos _
  have hi (i : ι) : Integrable (K i) := by
    have hc : Continuous (fun v : ℝ => poisson (v-(γ i-τ))) := poisson_continuous.comp (continuous_id.sub continuous_const)
    apply hg.mono' (hg.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    filter_upwards with v
    change ‖shifted F v * poisson (v-(γ i-τ))‖ ≤ shifted F v
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hg0 _) (poisson_nonnegative _))]
    exact mul_le_of_le_one_right (hg0 _) (poisson_upper _)
  have hlow := Finset.sum_le_sum (s:=s) (fun i _ =>
    mul_le_mul_of_nonneg_left (dominates_convolution hF hpos (γ i-τ) (hi i)) (Nat.cast_nonneg (m i)))
  have hlow' : 2*(∑ i ∈ s, (m i:ℝ)*F |γ i-τ|) ≤ ∫ v : ℝ, ∑ i ∈ s, (m i:ℝ)*K i v := by
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
    simp only [integral_const_mul,Finset.mul_sum]
    convert hlow using 1
    apply Finset.sum_congr rfl; intro i _; ring
  let C := A+Real.log (4+|τ|)+0.2
  have hafter (v : ℝ) : (∑ i ∈ s, (m i:ℝ)*K i v) ≤ (C*shifted F v+shifted F v*Real.log (1+|v|/4))/2 := by
    have hz := hden (v+τ)
    have he : (∑ i ∈ s, (m i:ℝ)*K i v) = shifted F v * ∑ i ∈ s, (m i:ℝ)*poisson (v+τ-γ i) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      unfold K; rw [show v-(γ i-τ)=v+τ-γ i by ring]; ring
    rw [he]
    have hpr : 4 + |v+τ| ≤ (4+|τ|)*(1+|v|/4) := by
      nlinarith only [abs_add_le v τ,mul_nonneg (abs_nonneg τ) (abs_nonneg v)]
    have hln := Real.log_le_log (by positivity : 0 < 4+|v+τ|) hpr
    rw [Real.log_mul (by positivity : 4+|τ| ≠ 0) (by positivity : 1+|v|/4 ≠ 0)] at hln
    have hconst : (A+Real.log (4+|v+τ|)+0.2)/2 ≤ (C+Real.log (1+|v|/4))/2 := by dsimp [C]; linarith
    exact (mul_le_mul_of_nonneg_left (hz.trans hconst) (hg0 _)).trans_eq (by ring)
  have hup := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => Finset.sum_nonneg
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hg0 _) (poisson_nonnegative _)))))
    (((hg.const_mul C).add hlog).div_const 2) (Filter.Eventually.of_forall hafter)
  rw [integral_div] at hup
  simp only [Pi.add_apply] at hup
  rw [integral_add (hg.const_mul C) hlog,integral_const_mul] at hup
  dsimp only [K,C] at hlow' hup
  linarith only [hlow',hup]

end
end ChenSections.LowerSwitchedProofPoissonConvolution
