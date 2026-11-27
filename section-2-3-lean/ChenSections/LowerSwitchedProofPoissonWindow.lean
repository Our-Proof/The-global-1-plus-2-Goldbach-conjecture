import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mass of the Poisson kernel in the radius-two window exceeds 2.
A lower Darboux sum has 64 rational summands on each half. -/

namespace ChenSections.LowerSwitchedProofPoissonWindow
open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section

def poisson (t : ℝ) := (5/4)/( (5/4)^2+t^2)

theorem poisson_nonnegative (t : ℝ) : 0 ≤ poisson t := by unfold poisson; positivity
theorem poisson_continuous : Continuous poisson := continuous_const.div
  (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity)

private def grid (n : ℕ) : ℝ := (n:ℝ)/32
private def rational (n : ℕ) : ℚ := (1/32)*(5/4)/((5/4)^2+(((n:ℚ)+1)/32)^2)

theorem positive_half : (1:ℝ) ≤ ∫ t in (0:ℝ)..2, poisson t := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=grid) (n:=64)
    (fun _ _ => poisson_continuous.intervalIntegrable _ _)
  have hg0 : grid 0 = 0 := by norm_num [grid]
  have hg64 : grid 64 = 2 := by norm_num [grid]
  rw [hg0,hg64] at h
  have hcell (n : ℕ) : (rational n:ℝ) ≤ ∫ t in grid n..grid (n+1), poisson t := by
    have hg : grid n ≤ grid (n+1) := by unfold grid; push_cast; linarith
    have hs (t) (ht : t ∈ Icc (grid n) (grid (n+1))) : poisson (grid (n+1)) ≤ poisson t := by
      have ht0 : 0 ≤ t := (by dsimp [grid]; positivity : 0 ≤ grid n).trans ht.1
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith only [pow_le_pow_left₀ ht0 ht.2 2]
    have hi := intervalIntegral.integral_mono_on (μ:=volume) hg intervalIntegrable_const (poisson_continuous.intervalIntegrable _ _) hs
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    refine le_trans (le_of_eq ?_) hi
    unfold rational grid poisson
    push_cast
    ring
  have hcert : (1:ℚ) ≤ ∑ n ∈ Finset.range 64, rational n := by decide +kernel
  have hnum := (Rat.cast_le (K:=ℝ)).mpr hcert
  push_cast at hnum
  exact (hnum.trans (Finset.sum_le_sum (fun n _ => hcell n))).trans_eq h

theorem translated_mass (w : ℝ) :
    2 ≤ ∫ v in (w-2)..(w+2), poisson (v-w) := by
  have hshift := intervalIntegral.integral_comp_sub_right poisson w (a:=w-2) (b:=w+2)
  rw [hshift,show w-2-w = -2 by ring,show w+2-w = 2 by ring]
  have hneg := intervalIntegral.integral_comp_neg poisson (a:=(-2:ℝ)) (b:=0)
  have he (t : ℝ) : poisson (-t) = poisson t := by simp [poisson]
  simp only [he,neg_neg,neg_zero] at hneg
  have hin := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (poisson_continuous.intervalIntegrable (-2) 0)
    (poisson_continuous.intervalIntegrable 0 2)
  linarith only [hneg,hin,positive_half]

end
end ChenSections.LowerSwitchedProofPoissonWindow
