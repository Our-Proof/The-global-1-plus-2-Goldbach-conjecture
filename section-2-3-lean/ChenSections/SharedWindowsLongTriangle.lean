import ChenSections.SharedWindowsLongRectangle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith

namespace ChenSections.LongWindows

open Real Set MeasureTheory Filter
noncomputable section

theorem integral_cut_above {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, if c ≤ x then f x else 0) = ∫ x in c..b, f x := by
  have he : (∫ x in a..b, if c ≤ x then f x else 0) = ∫ x in a..b, (Ioi c).indicator f x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne (μ:=volume) c] with x hx hmem
    by_cases h : c ≤ x
    · simp [h,Set.indicator,lt_of_le_of_ne h hx.symm]
    · simp [h,Set.indicator,show ¬c<x from fun hh => h hh.le]
  have hset : Ioi c ∩ Ioc a b = Ioc c b := by
    ext x; constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,hac.trans_lt h.1,h.2⟩
  rw [he,intervalIntegral.integral_of_le (hac.trans hcb),intervalIntegral.integral_of_le hcb,
    MeasureTheory.integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hset]

theorem integral_cut_below {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, if x ≤ c then f x else 0) = ∫ x in a..c, f x := by
  simpa only [Set.indicator_apply, Set.mem_setOf_eq] using
    (intervalIntegral.integral_indicator (μ:=volume) (f:=f) (show c ∈ Icc a b from ⟨hac,hcb⟩))

/-- A change of order over a right triangle inside a compact rectangle.
The straight boundary is retained in both inner integrals. -/
theorem triangle_swap {Y B A : ℝ} (hY : Y ≤ B) (hA : 2*Y ≤ A) (hB : A ≤ B+Y)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) ((Icc Y B) ×ˢ (Icc (2*Y) A))) :
    (∫ u in Y..B, ∫ w in (2*Y)..A, if u+Y ≤ w then f u w else 0) =
      ∫ w in (2*Y)..A, ∫ u in Y..(w-Y), f u w := by
  let s := {x : ℝ × ℝ | x.1+Y ≤ x.2}
  have hs : MeasurableSet s := measurableSet_le (measurable_fst.add_const Y) measurable_snd
  have hprod : Integrable (Function.uncurry fun u w : ℝ => if u+Y ≤ w then f u w else 0)
      ((volume.restrict (Ioc Y B)).prod (volume.restrict (Ioc (2*Y) A))) := by
    exact (rectangle_integrable hf).indicator hs
  rw [rectangle_swap hY hA hprod]
  apply intervalIntegral.integral_congr
  intro w hw
  rw [Set.uIcc_of_le hA] at hw
  have hl : Y ≤ w-Y := by linarith [hw.1]
  have hu : w-Y ≤ B := by linarith [hw.2]
  convert integral_cut_below hl hu (fun u => f u w) using 1
  apply intervalIntegral.integral_congr; intro u _
  dsimp
  by_cases h : u+Y ≤ w
  · simp [h,show u ≤ w-Y by linarith]
  · simp [h,show ¬u ≤ w-Y by linarith]

end
end ChenSections.LongWindows
