import ChenSections.LowerSwitch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Analytic majorant used by the directed-rational outer-prime certificate.
The finite quadrature is an upper Darboux sum for the logarithmic factor,
with the original positive exponential-polynomial density integrated exactly. -/

namespace ChenSections.LowerSwitchedProofOuter

open MeasureTheory Set LowerSwitch
open scoped Interval BigOperators
noncomputable section

def kernelDensity (v : ℝ) := Real.exp (-v) * switchedWeight (Real.exp (-v))

def logKernel (x : ℝ) := Real.log (1+x)/(1+x/2)

def continuousKernel (w : ℝ) : ℝ :=
  logKernel (max (w-2*(243/16)) 0/(243/16))/(243/16)

def sharpOuterTerm (u : ℝ) : ℝ :=
  129/2 * ∫ v in (0:ℝ)..(274/32), kernelDensity v * continuousKernel (43-u-v)

theorem continuousKernel_formula {w : ℝ} (hw : 2*(243/16) ≤ w) :
    continuousKernel w = (2/w)*Real.log ((w-243/16)/(243/16)) := by
  have hp : 0 < w := by linarith
  unfold continuousKernel logKernel
  rw [max_eq_left (sub_nonneg.mpr hw)]
  have he : 1+(w-2*(243/16))/(243/16) = (w-243/16)/(243/16) := by ring
  rw [he]
  field_simp
  ring

theorem continuousKernel_zero {w : ℝ} (hw : w ≤ 2*(243/16)) : continuousKernel w = 0 := by
  simp [continuousKernel,logKernel,max_eq_right (sub_nonpos.mpr hw)]

/-- Integrating the two harmonic long-prime measures over the sum of their
logarithms gives exactly the kernel used by the prime quadrature. -/
theorem harmonic_convolution {w : ℝ} (hw : 2*(243/16) ≤ w) :
    (∫ t in (243/16:ℝ)..(w-243/16), 1/(t*(w-t))) = continuousKernel w := by
  let F := fun t : ℝ => (Real.log t-Real.log (w-t))/w
  have hwp : 0 < w := by linarith
  have hend : 243/16 ≤ w-243/16 := by linarith
  have hpos (t) (ht : t ∈ Set.uIcc (243/16:ℝ) (w-243/16)) : 0 < t ∧ 0 < w-t := by
    rw [Set.uIcc_of_le hend] at ht
    constructor <;> linarith [ht.1,ht.2]
  have hD (t) (ht : t ∈ Set.uIcc (243/16:ℝ) (w-243/16)) : HasDerivAt F (1/(t*(w-t))) t := by
    obtain ⟨ht₁,ht₂⟩ := hpos t ht
    have hwt : HasDerivAt (fun y : ℝ => w-y) (-1) t := by simpa using (hasDerivAt_id t).const_sub w
    have hd := ((Real.hasDerivAt_log ht₁.ne').sub ((Real.hasDerivAt_log ht₂.ne').comp t hwt)).div_const w
    change HasDerivAt (fun t : ℝ => (Real.log t-Real.log (w-t))/w) (1/(t*(w-t))) t
    convert hd using 1
    · rfl
    · field_simp [hwp.ne',ht₁.ne',ht₂.ne'] <;> ring
  have hc : ContinuousOn (fun t : ℝ => 1/(t*(w-t))) (Set.uIcc (243/16) (w-243/16)) :=
    continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      (fun t ht => mul_ne_zero (hpos t ht).1.ne' (hpos t ht).2.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hc.intervalIntegrable,continuousKernel_formula hw]
  unfold F
  rw [sub_sub_cancel,Real.log_div (by linarith : w-243/16 ≠ 0) (by norm_num)]
  ring

private theorem density_continuous : Continuous kernelDensity := by
  unfold kernelDensity switchedWeight logTruncation
  fun_prop

private theorem kernel_continuous : Continuous continuousKernel := by
  unfold continuousKernel logKernel
  apply Continuous.div_const
  apply Continuous.div
  · apply Continuous.log (by fun_prop)
    intro x
    positivity
  · fun_prop
  · intro x
    positivity

/-- Equality with the paper's integral truncated to the physical triangle
0≤v≤43−2Y−u. The extra part of the common quadrature interval is identically zero. -/
theorem sharpOuterTerm_formula {u : ℝ} (hl : 65/16 ≤ u) (hu : u ≤ 12.625) :
    sharpOuterTerm u = 129/2 * ∫ v in (0:ℝ)..(43-2*(243/16)-u), kernelDensity v *
      ((2/(43-u-v))*Real.log ((43-u-v-243/16)/(243/16))) := by
  let d := 43-2*(243/16)-u
  let f := fun v => kernelDensity v * continuousKernel (43-u-v)
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hend : d ≤ 274/32 := by dsimp [d]; linarith
  have hc : Continuous f := density_continuous.mul (kernel_continuous.comp (by fun_prop))
  have hz : (∫ v in d..(274/32), f v) = 0 := by
    have he : (∫ v in d..(274/32), f v) = ∫ _v in d..(274/32), (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hend] at hv
      have h := hv.1
      dsimp [d] at h
      simp [f,continuousKernel_zero (show 43-u-v ≤ 2*(243/16) by linarith)]
    simpa using he
  unfold sharpOuterTerm
  change _ * (∫ v in (0:ℝ)..(274/32), f v) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 d)
    (hc.intervalIntegrable d (274/32)),hz,add_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le hd] at hv
  have h := hv.2
  dsimp [d] at h
  simp [f,continuousKernel_formula (show 2*(243/16) ≤ 43-u-v by linarith)]

theorem density_nonnegative {v : ℝ} (hv : 0 ≤ v) : 0 ≤ kernelDensity v := by
  apply mul_nonneg (Real.exp_pos _).le
  exact switchedWeight_nonneg (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv))

/-- An elementary sharp-cutoff envelope which avoids a second-derivative
remainder or a prime harmonic constant. -/
theorem logKernel_le {x : ℝ} (hx : 0 ≤ x) : logKernel x ≤ x/(1+x) := by
  have hpos : 0 < 1+x := by linarith
  have hs := Real.self_le_sinh_iff.mpr (Real.log_nonneg (show 1 ≤ 1+x by linarith))
  rw [Real.sinh_eq,Real.exp_log hpos,Real.exp_neg,Real.exp_log hpos] at hs
  have hs' := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hs
  have hb : 0 ≤ (1+x)*((1+x)-(1+x)⁻¹-2*Real.log (1+x)) :=
    mul_nonneg hpos.le (by linarith)
  field_simp at hb
  unfold logKernel
  apply (div_le_div_iff₀ (by positivity) hpos).mpr
  nlinarith only [hb]

def cellEndpoint (j : ℕ) : ℝ := (j:ℝ)/32

def cellMass (j : ℕ) : ℝ := ∫ v in cellEndpoint j..cellEndpoint (j+1), kernelDensity v

def cellEnvelope (i j : ℕ) : ℝ :=
  ((274-i-j:ℕ):ℝ)/(486+((274-i-j:ℕ):ℝ))

theorem cell_majorant (i j : ℕ) {u v : ℝ} (hu : 65/16+cellEndpoint i ≤ u)
    (hv : cellEndpoint j ≤ v) :
    continuousKernel (43-u-v) ≤ cellEnvelope i j/(243/16) := by
  have hi := hu
  have hj := hv
  dsimp [cellEndpoint] at hi hj
  have hdiff : 32*max (43-u-v-2*(243/16)) 0 ≤ ((274-i-j:ℕ):ℝ) := by
    by_cases h : i+j ≤ 274
    · have h₁ : i ≤ 274 := by omega
      have h₂ : j ≤ 274-i := by omega
      rw [Nat.cast_sub h₂,Nat.cast_sub h₁]
      push_cast
      have h' : (i:ℝ)+j ≤ 274 := by exact_mod_cast h
      rcases le_total 0 (43-u-v-2*(243/16)) with h₃ | h₃
      · rw [max_eq_left h₃]
        linarith
      · rw [max_eq_right h₃]
        linarith
    · have hk : 274-i-j=0 := by omega
      have h' : (274:ℝ) < (i:ℝ)+j := by exact_mod_cast (lt_of_not_ge h)
      rw [hk,max_eq_right (by linarith : 43-u-v-2*(243/16) ≤ 0)]
      norm_num
  unfold continuousKernel
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (logKernel_le (by positivity)).trans ?_
  unfold cellEnvelope
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hdiff]

theorem sharpOuterTerm_le_grid (i : ℕ) {u : ℝ} (hu : 65/16+cellEndpoint i ≤ u) :
    sharpOuterTerm u ≤ (129/2)/(243/16) *
      ∑ j ∈ Finset.range 274, cellMass j * cellEnvelope i j := by
  let f := fun v => kernelDensity v * continuousKernel (43-u-v)
  have hc : Continuous f := density_continuous.mul (kernel_continuous.comp (by fun_prop))
  have hi (j : ℕ) : IntervalIntegrable f volume (cellEndpoint j) (cellEndpoint (j+1)) :=
    hc.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a:=cellEndpoint) (n:=274) (fun j hj => hi j)
  have hzero : cellEndpoint 0=0 := by norm_num [cellEndpoint]
  have hlast : cellEndpoint 274=274/32 := by norm_num [cellEndpoint]
  rw [hzero,hlast] at hsum
  have hb (j : ℕ) : (∫ v in cellEndpoint j..cellEndpoint (j+1), f v) ≤
      cellMass j * (cellEnvelope i j/(243/16)) := by
    rw [cellMass,←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on (by dsimp [cellEndpoint]; push_cast; linarith) (hi j)
      ((density_continuous.mul continuous_const).intervalIntegrable _ _)
    intro v hv
    exact mul_le_mul_of_nonneg_left (cell_majorant i j hu hv.1)
      (density_nonnegative ((by positivity : 0 ≤ (j:ℝ)/32).trans hv.1))
  unfold sharpOuterTerm
  change 129/2 * (∫ v in (0:ℝ)..(274/32), f v) ≤ _
  rw [←hsum]
  calc
    _ ≤ 129/2 * ∑ j ∈ Finset.range 274, cellMass j * (cellEnvelope i j/(243/16)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hb j)) (by norm_num)
    _ = _ := by
      simp_rw [←mul_div_assoc]
      rw [←Finset.sum_div]
      ring

end
end ChenSections.LowerSwitchedProofOuter
