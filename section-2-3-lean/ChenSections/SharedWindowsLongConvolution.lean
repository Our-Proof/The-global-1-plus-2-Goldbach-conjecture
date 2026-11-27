import ChenSections.SharedWindowsLongUniform
import ChenSections.SharedWindowsLongTriangle
import ChenSections.LowerSwitchedProofOuter

namespace ChenSections.LongWindows

open Real Set MeasureTheory LowerSwitchedProofOuter
noncomputable section

def sharpMass (A : ℝ) := ∫ u in (243/16:ℝ)..24, ∫ v in (243/16:ℝ)..24,
  (1/(u*v))*positiveProfile (A-u-v)

private def shiftedDensity (A u w : ℝ) := (1/(u*(w-u)))*positiveProfile (A-w)

private theorem shifted_cont {A u w : ℝ} (hu : 0<u) (hw : u<w) :
    ContinuousAt (shiftedDensity A u) w := by
  change ContinuousAt (fun x : ℝ => (1/(u*(x-u)))*positiveProfile (A-x)) w
  apply ContinuousAt.mul
  · exact continuousAt_const.div (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
      (mul_ne_zero hu.ne' (sub_ne_zero.mpr hw.ne'))
  · exact (positiveProfile_continuous.comp (continuous_const.sub continuous_id)).continuousAt

private theorem shifted_row {Y B A u : ℝ} (hY : 0 < Y) (hu : Y ≤ u) (huB : u ≤ B)
    (hA : 2*Y ≤ A) (hB : A ≤ B+Y) :
    (∫ v in Y..B, (1/(u*v))*positiveProfile (A-u-v)) =
      ∫ w in (2*Y)..A, if u+Y ≤ w then shiftedDensity A u w else 0 := by
  have hYB := hu.trans huB
  have hu0 := hY.trans_le hu
  have h₂ : 2*Y ≤ u+Y := by linarith
  have h₃ : A ≤ u+B := by linarith
  by_cases hcut : u+Y ≤ A
  · rw [integral_cut_above h₂ hcut]
    have hInt {a b : ℝ} (ha : u+Y ≤ a) (hab : a≤b) :
        IntervalIntegrable (shiftedDensity A u) volume a b :=
      (show ContinuousOn (shiftedDensity A u) (Set.Icc a b) from
        fun x hx => (shifted_cont hu0 (by linarith [hx.1])).continuousWithinAt).intervalIntegrable_of_Icc hab
    have hz : (∫ w in A..u+B, shiftedDensity A u w) = 0 := by
      rw [←intervalIntegral.integral_zero (a:=A) (b:=u+B) (μ:=volume) (E:=ℝ)]
      apply intervalIntegral.integral_congr; intro w hw
      rw [Set.uIcc_of_le h₃] at hw
      simp only [shiftedDensity,positiveProfile_zero (sub_nonpos.mpr hw.1),mul_zero]
    calc
      _ = ∫ v in Y..B, shiftedDensity A u (u+v) := by
        apply intervalIntegral.integral_congr; intro v _
        simp only [shiftedDensity,add_sub_cancel_left,show A-(u+v)=A-u-v by ring]
      _ = ∫ w in u+Y..u+B, shiftedDensity A u w := intervalIntegral.integral_comp_add_left _ _
      _ = _ := by rw [←intervalIntegral.integral_add_adjacent_intervals (hInt le_rfl hcut) (hInt hcut h₃),
        hz,add_zero]
  · have hleft : (∫ v in Y..B, (1/(u*v))*positiveProfile (A-u-v)) = 0 := by
      rw [←intervalIntegral.integral_zero (a:=Y) (b:=B) (μ:=volume) (E:=ℝ)]
      apply intervalIntegral.integral_congr; intro v hv
      rw [Set.uIcc_of_le hYB] at hv
      simp only [positiveProfile_zero (by linarith [hv.1] : A-u-v ≤ 0),mul_zero]
    rw [hleft,←intervalIntegral.integral_zero (a:=2*Y) (b:=A) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr; intro w hw
    rw [Set.uIcc_of_le hA] at hw
    simp [show ¬u+Y≤w from fun h => hcut (h.trans hw.2)]

theorem sharp_convolution {A : ℝ} (hA : 2*(243/16) ≤ A) (hA' : A ≤ 39) :
    sharpMass A = ∫ w in 2*(243/16)..A, positiveProfile (A-w)*continuousKernel w := by
  let Y : ℝ := 243/16
  have hY : 0<Y := by norm_num [Y]
  have hB : A ≤ 24+Y := by dsimp [Y]; linarith
  have hYB : Y ≤ 24 := by norm_num [Y]
  have hcont : ContinuousOn (Function.uncurry (shiftedDensity A))
      ((Set.Icc Y 24) ×ˢ (Set.Icc (2*Y) A)) := by
    change ContinuousOn (fun x : ℝ × ℝ => (1/(x.1*(x.2-x.1)))*positiveProfile (A-x.2)) _
    apply ContinuousOn.mul
    · apply continuousOn_const.div (continuousOn_fst.mul (continuousOn_snd.sub continuousOn_fst))
      intro x hx
      exact mul_ne_zero (hY.trans_le hx.1.1).ne' (sub_ne_zero.mpr (show x.1<x.2 by
        have h1 := hx.1.2; have h2 := hx.2.1; dsimp [Y] at h2; linarith).ne')
    · exact (positiveProfile_continuous.comp (continuous_const.sub continuous_snd)).continuousOn
  unfold sharpMass
  calc
    _ = ∫ u in Y..24, ∫ w in (2*Y)..A, if u+Y≤w then shiftedDensity A u w else 0 := by
      apply intervalIntegral.integral_congr; intro u hu
      rw [Set.uIcc_of_le hYB] at hu
      exact shifted_row hY hu.1 hu.2 hA hB
    _ = ∫ w in (2*Y)..A, ∫ u in Y..(w-Y), shiftedDensity A u w :=
      triangle_swap hYB hA hB _ hcont
    _ = _ := by
      apply intervalIntegral.integral_congr; intro w hw
      rw [Set.uIcc_of_le hA] at hw
      dsimp only [shiftedDensity]
      rw [intervalIntegral.integral_mul_const,harmonic_convolution hw.1,mul_comm]

theorem sharp_zero {A : ℝ} (hA : A ≤ 2*(243/16)) : sharpMass A = 0 := by
  let Y : ℝ := 243/16
  have hYB : Y ≤ 24 := by norm_num [Y]
  unfold sharpMass
  rw [←intervalIntegral.integral_zero (a:=Y) (b:=24) (μ:=volume) (E:=ℝ)]
  apply intervalIntegral.integral_congr; intro u hu
  rw [Set.uIcc_of_le hYB] at hu
  rw [←intervalIntegral.integral_zero (a:=Y) (b:=24) (μ:=volume) (E:=ℝ)]
  apply intervalIntegral.integral_congr; intro v hv
  rw [Set.uIcc_of_le hYB] at hv
  simp only [positiveProfile_zero (by change A≤2*Y at hA; linarith [hu.1,hv.1] : A-u-v≤0),mul_zero]

end
end ChenSections.LongWindows
