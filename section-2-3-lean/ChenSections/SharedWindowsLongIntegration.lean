import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact second integration by parts for positive-part atoms. The identity
keeps both endpoint derivatives, including jumps of a piecewise smooth ramp. -/
namespace ChenSections.LongWindows

open Set MeasureTheory
open scoped Interval

private theorem segment_linear {a b z : ℝ} (hab : a ≤ b)
    {f slope curvature : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (slope x) x)
    (hs : ∀ x ∈ Icc a b, HasDerivAt slope (curvature x) x)
    (hc : ContinuousOn curvature (Icc a b)) :
    (∫ x in a..b, (x-z)*curvature x) =
      (b-z)*slope b - f b - ((a-z)*slope a - f a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (t-z)*slope t - f t)
  · intro x hx
    rw [uIcc_of_le hab] at hx
    have hd : HasDerivAt (fun t : ℝ => (t-z)*slope t - f t)
        (1*slope x + (x-z)*curvature x - slope x) x :=
      (((hasDerivAt_id x).sub_const z).mul (hs x hx)).sub (hf x hx)
    convert hd using 1 <;> ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuous_id.sub continuous_const).continuousOn.mul hc

/-- The entire contribution of one smooth segment, expressed using
(x−z)₊. This holds on either side of both endpoints and at an atom. -/
theorem positivePart_segment {a b z : ℝ} (hab : a ≤ b)
    {f slope curvature : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (slope x) x)
    (hs : ∀ x ∈ Icc a b, HasDerivAt slope (curvature x) x)
    (hc : ContinuousOn curvature (Icc a b)) :
    (∫ x in a..b, max (x-z) 0 * curvature x) +
      max (a-z) 0 * slope a - max (b-z) 0 * slope b =
        f (max a (min z b)) - f b := by
  by_cases hza : z ≤ a
  · have hzb := hza.trans hab
    have he : (∫ x in a..b, max (x-z) 0 * curvature x) =
        ∫ x in a..b, (x-z)*curvature x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      simp only [max_eq_left (sub_nonneg.mpr (hza.trans hx.1))]
    rw [he, segment_linear hab hf hs hc, max_eq_left (sub_nonneg.mpr hza),
      max_eq_left (sub_nonneg.mpr hzb), min_eq_left hzb, max_eq_left hza]
    ring
  by_cases hbz : b ≤ z
  · have he : (∫ x in a..b, max (x-z) 0 * curvature x) = 0 := by
      calc
        _ = ∫ _x in a..b, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le hab] at hx
          simp only [max_eq_right (sub_nonpos.mpr (hx.2.trans hbz)), zero_mul]
        _ = 0 := by simp
    rw [he, max_eq_right (sub_nonpos.mpr (hab.trans hbz)), max_eq_right (sub_nonpos.mpr hbz),
      min_eq_right hbz, max_eq_right hab]
    ring
  have haz : a ≤ z := le_of_not_ge hza
  have hzb : z ≤ b := le_of_not_ge hbz
  have sub₁ : Icc a z ⊆ Icc a b := Icc_subset_Icc le_rfl hzb
  have sub₂ : Icc z b ⊆ Icc a b := Icc_subset_Icc haz le_rfl
  have hcont : ContinuousOn (fun x => max (x-z) 0 * curvature x) (Icc a b) :=
    ((continuous_id.sub continuous_const).max continuous_const).continuousOn.mul hc
  have hpiece₁ : IntervalIntegrable (fun x => max (x-z) 0 * curvature x) volume a z := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le haz]; exact hcont.mono sub₁
  have hpiece₂ : IntervalIntegrable (fun x => max (x-z) 0 * curvature x) volume z b := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hzb]; exact hcont.mono sub₂
  have h₁ : (∫ x in a..z, max (x-z) 0 * curvature x) = 0 := by
    calc
      _ = ∫ _x in a..z, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le haz] at hx
        simp only [max_eq_right (sub_nonpos.mpr hx.2), zero_mul]
      _ = 0 := by simp
  have h₂ : (∫ x in z..b, max (x-z) 0 * curvature x) =
      ∫ x in z..b, (x-z)*curvature x := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [uIcc_of_le hzb] at hx
    simp only [max_eq_left (sub_nonneg.mpr hx.1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals hpiece₁ hpiece₂, h₁, h₂,
    segment_linear hzb (fun x hx => hf x (sub₂ hx)) (fun x hx => hs x (sub₂ hx)) (hc.mono sub₂),
    max_eq_right (sub_nonpos.mpr haz), max_eq_left (sub_nonneg.mpr hzb), min_eq_left hzb,
    max_eq_right haz]
  ring

end ChenSections.LongWindows
