import ChenSections.SharedWindowsLongDouble
import ChenSections.SharedWindowsLongStrip
import ChenSections.SharedWindowsLongConvolution

namespace ChenSections.LongWindows

open Real Set MeasureTheory
noncomputable section

def pairDensity (A u v : ℝ) := longDensity u*longDensity v*positiveProfile (A-u-v)
def rectangleMass (A a b c d : ℝ) := ∫ u in a..b, ∫ v in c..d, pairDensity A u v

private theorem pair_cont {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (A : ℝ) :
    ContinuousOn (Function.uncurry (pairDensity A)) ((Set.Icc a b) ×ˢ (Set.Icc c d)) :=
  (((longDensity_cont ha).comp continuousOn_fst (fun _ h => h.1)).mul
    ((longDensity_cont hc).comp continuousOn_snd (fun _ h => h.2))).mul
    (positiveProfile_continuous.comp ((continuous_const.sub continuous_fst).sub continuous_snd)).continuousOn

private theorem slice_integrable {a b c d : ℝ} (ha : 0<a) (hc : 0<c) (hab : a≤b) (hcd : c≤d) (A : ℝ) :
    IntervalIntegrable (fun u => ∫ v in c..d, pairDensity A u v) volume a b :=
  rectangle_slice_integrable hab hcd (rectangle_integrable (pair_cont ha hc A))

theorem rectangleMass_swap {a b c d : ℝ} (ha : 0<a) (hc : 0<c) (hab : a≤b) (hcd : c≤d) (A : ℝ) :
    rectangleMass A a b c d = rectangleMass A c d a b := by
  unfold rectangleMass
  rw [rectangle_swap hab hcd (rectangle_integrable (pair_cont ha hc A))]
  apply intervalIntegral.integral_congr; intro v hv
  apply intervalIntegral.integral_congr; intro u hu
  dsimp [pairDensity]
  rw [show A-u-v=A-v-u by ring,mul_comm (longDensity u)]

theorem rectangleMass_split {a b e c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hab : a≤b) (hbe : b≤e) (hcd : c≤d) (A : ℝ) :
    rectangleMass A a e c d = rectangleMass A a b c d + rectangleMass A b e c d :=
  (intervalIntegral.integral_add_adjacent_intervals (slice_integrable ha hc hab hcd A)
    (slice_integrable (ha.trans_le hab) hc hbe hcd A)).symm

theorem strip_cost (A c d : ℝ) (hc : 15.0875 ≤ c) (hcd : c ≤ d) :
    rectangleMass A 15.0875 (243/16) c d ≤ 0.05/(6*15.0875^2) := by
  have hT : (0:ℝ)<15.0875 := by norm_num
  have hTY : (15.0875:ℝ)≤243/16 := by norm_num
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hTY (slice_integrable hT (hT.trans_le hc) hTY hcd A)
    (((longDensity_cont hT).intervalIntegrable_of_Icc hTY).mul_const ((1/15.0875)*(1/6):ℝ))
    (fun u (hu : u ∈ Set.Icc 15.0875 (243/16)) => by
      have h := mul_le_mul_of_nonneg_left (density_slice_mass (A-u) c d hc hcd)
        (longDensity_nonneg (hT.le.trans hu.1))
      rw [←intervalIntegral.integral_const_mul] at h
      convert h using 1
      apply intervalIntegral.integral_congr; intro v hv
      dsimp [pairDensity]; ring)
  rw [intervalIntegral.integral_mul_const] at hi
  apply hi.trans
  apply (mul_le_mul_of_nonneg_right ramp_strip_mass (by norm_num : (0:ℝ) ≤ (1/15.0875)*(1/6))).trans
  norm_num

private theorem sharp_density {u : ℝ} (hu : 243/16 ≤ u) : longDensity u = 1/u := by
  unfold longDensity clippedRamp
  rw [min_eq_left ((show 1 ≤ 10*(u-15.0875) by linarith).trans (le_max_right _ _))]

theorem double_to_sharp (A : ℝ) :
    doubleIntegral A ≤ sharpMass A + 0.1/(6*15.0875^2) := by
  let T : ℝ := 15.0875
  let Y : ℝ := 243/16
  have hT : 0<T := by norm_num [T]
  have hTY : T≤Y := by norm_num [T,Y]
  have hYB : Y≤24 := by norm_num [Y]
  have hY := hT.trans_le hTY
  have hTB := hTY.trans hYB
  have hsh : rectangleMass A Y 24 Y 24 = sharpMass A := by
    unfold rectangleMass sharpMass
    apply intervalIntegral.integral_congr; intro u hu
    apply intervalIntegral.integral_congr; intro v hv
    rw [Set.uIcc_of_le hYB] at hu hv
    dsimp only [pairDensity]
    rw [sharp_density hu.1,sharp_density hv.1]
    ring
  change rectangleMass A T 24 T 24 ≤ _
  rw [rectangleMass_split hT hT hTY hYB hTB A,rectangleMass_swap hY hT hYB hTB A,
    rectangleMass_split hT hY hTY hYB hYB A,hsh]
  linarith only [strip_cost A T 24 le_rfl hTB,strip_cost A Y 24 hTY hYB]

end
end ChenSections.LongWindows
