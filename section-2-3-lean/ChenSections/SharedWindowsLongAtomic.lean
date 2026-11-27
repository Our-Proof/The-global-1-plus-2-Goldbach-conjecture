import ChenSections.SharedWindowsLongIntegration
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Comparison of finite positive-part atomic moments with the Lebesgue
quadratic moment. The affine part is arbitrary and cancels after adjoining
continuous segments with zero external endpoints. -/
namespace ChenSections.LongWindows

open Set MeasureTheory Finset
open scoped Interval
noncomputable section

def atomicMoment {ι : Type*} (s : Finset ι) (point weight : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, weight i * max (x-point i) 0

def momentAction (a b : ℝ) (slope curvature potential : ℝ → ℝ) : ℝ :=
  (∫ x in a..b, potential x * curvature x) + potential a*slope a - potential b*slope b

theorem segment_atomic {ι : Type*} (s : Finset ι) (point weight : ι → ℝ)
    {a b : ℝ} (hab : a ≤ b) {f slope curvature : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (slope x) x)
    (hs : ∀ x ∈ Icc a b, HasDerivAt slope (curvature x) x)
    (hc : ContinuousOn curvature (Icc a b)) :
    ∑ i ∈ s, weight i * (f (max a (min (point i) b))-f b) =
      momentAction a b slope curvature (atomicMoment s point weight) := by
  classical
  have hi (i : ι) : IntervalIntegrable (fun x => weight i * (max (x-point i) 0 * curvature x))
      volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (((continuous_id.sub continuous_const).max continuous_const).continuousOn.mul hc)
  have he : (∫ x in a..b, atomicMoment s point weight x * curvature x) =
      ∑ i ∈ s, weight i * ∫ x in a..b, max (x-point i) 0 * curvature x := by
    unfold atomicMoment
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    simp_rw [intervalIntegral.integral_const_mul]
  unfold momentAction
  rw [he]
  unfold atomicMoment
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i hi
  rw [← positivePart_segment (z := point i) hab hf hs hc]
  ring

def quadraticMoment (linear constant x : ℝ) := x^2/2 + linear*x + constant

theorem segment_quadratic {a b : ℝ} (hab : a ≤ b) (linear constant : ℝ)
    {f slope curvature : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (slope x) x)
    (hs : ∀ x ∈ Icc a b, HasDerivAt slope (curvature x) x)
    (hc : ContinuousOn curvature (Icc a b)) :
    momentAction a b slope curvature (quadraticMoment linear constant) =
      (∫ x in a..b, f x) + (a+linear)*f a - (b+linear)*f b := by
  have hq (x : ℝ) : HasDerivAt (quadraticMoment linear constant) (x+linear) x := by
    unfold quadraticMoment
    convert (((((hasDerivAt_id x).pow 2).div_const 2).add ((hasDerivAt_id x).const_mul linear)).add_const constant)
      using 1
    · rfl
    · simp [id_eq]
      <;> ring
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hi₁ : IntervalIntegrable (fun x => quadraticMoment linear constant x * curvature x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    have hcont : ContinuousOn (quadraticMoment linear constant) (Icc a b) :=
      fun x _ => (hq x).continuousAt.continuousWithinAt
    exact hcont.mul hc
  have hi₂ : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have hder : (∫ x in a..b, quadraticMoment linear constant x * curvature x - f x) =
      (quadraticMoment linear constant b * slope b - (b+linear)*f b) -
      (quadraticMoment linear constant a * slope a - (a+linear)*f a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => quadraticMoment linear constant x * slope x - (x+linear)*f x)
    · intro x hx
      rw [uIcc_of_le hab] at hx
      have h := ((hq x).mul (hs x hx)).sub (((hasDerivAt_id x).add_const linear).mul (hf x hx))
      convert h using 1
      · rfl
      · simp only [id_eq, one_mul]
        ring
    · exact hi₁.sub hi₂
  rw [intervalIntegral.integral_sub hi₁ hi₂] at hder
  unfold momentAction
  linarith

private theorem action_sub {a b : ℝ} (hab : a ≤ b) (slope : ℝ → ℝ)
    {curvature p q : ℝ → ℝ} (hc : ContinuousOn curvature (Icc a b))
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b)) :
    momentAction a b slope curvature (fun x => p x - q x) =
      momentAction a b slope curvature p - momentAction a b slope curvature q := by
  have hi (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b)) :
      IntervalIntegrable (fun x => g x * curvature x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]; exact hg.mul hc
  unfold momentAction
  simp only [sub_mul, intervalIntegral.integral_sub (hi p hp) (hi q hq)]
  ring

def twoPiece (a b c : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < a then 0 else if x ≤ b then f x else if x ≤ c then g x else 0

private theorem twoPiece_eq {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f g : ℝ → ℝ}
    (hA : f a = 0) (hB : f b = g b) (hC : g c = 0) (x : ℝ) :
    twoPiece a b c f g x = (f (max a (min x b))-f b) + (g (max b (min x c))-g c) := by
  unfold twoPiece
  by_cases hxa : x < a
  · have hxb := hxa.le.trans hab
    simp [hxa, min_eq_left hxb, max_eq_left hxa.le, min_eq_left (hxb.trans hbc),
      max_eq_left hxb, hA, hB, hC]
  by_cases hxb : x ≤ b
  · simp [hxa, hxb, min_eq_left hxb, max_eq_right (le_of_not_gt hxa),
      min_eq_left (hxb.trans hbc), max_eq_left hxb, hB, hC]
  by_cases hxc : x ≤ c
  · have hbx := le_of_not_ge hxb
    simp [hxa, hxb, hxc, min_eq_right hbx, max_eq_right hab,
      min_eq_left hxc, max_eq_right hbx, hC]
  · have hbx := le_of_not_ge hxb
    simp [hxa, hxb, hxc, min_eq_right hbx, max_eq_right hab,
      min_eq_right (le_of_not_ge hxc), max_eq_right hbc]

/-- No first derivative of the prime-counting error occurs. In particular,
the outer endpoint where the continuous ramp vanishes costs no θ-bound. -/
theorem compact_two_piece {ι : Type*} (s : Finset ι) (point weight : ι → ℝ)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (linear constant : ℝ)
    {f g df dg ddf ddg : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (hdf : ∀ x ∈ Icc a b, HasDerivAt df (ddf x) x) (hddf : ContinuousOn ddf (Icc a b))
    (hg : ∀ x ∈ Icc b c, HasDerivAt g (dg x) x)
    (hdg : ∀ x ∈ Icc b c, HasDerivAt dg (ddg x) x) (hddg : ContinuousOn ddg (Icc b c))
    (hA : f a = 0) (hB : f b = g b) (hC : g c = 0) :
    ∑ i ∈ s, weight i * twoPiece a b c f g (point i) =
      (∫ x in a..b, f x) + (∫ x in b..c, g x) +
      momentAction a b df ddf (fun x => atomicMoment s point weight x - quadraticMoment linear constant x) +
      momentAction b c dg ddg (fun x => atomicMoment s point weight x - quadraticMoment linear constant x) := by
  have hp : Continuous (atomicMoment s point weight) := by unfold atomicMoment; fun_prop
  have hq : Continuous (quadraticMoment linear constant) := by unfold quadraticMoment; fun_prop
  simp_rw [twoPiece_eq hab hbc hA hB hC, mul_add]
  rw [sum_add_distrib, segment_atomic s point weight hab hf hdf hddf,
    segment_atomic s point weight hbc hg hdg hddg,
    action_sub hab df hddf hp.continuousOn hq.continuousOn,
    action_sub hbc dg hddg hp.continuousOn hq.continuousOn,
    segment_quadratic hab linear constant hf hdf hddf,
    segment_quadratic hbc linear constant hg hdg hddg, hA, hB, hC]
  ring

end
end ChenSections.LongWindows
