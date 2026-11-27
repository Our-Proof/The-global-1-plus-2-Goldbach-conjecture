import ChenSections.LowerSwitchedProofMajorant
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Integration of the decreasing frequency majorant and its shifted
logarithmic moment on the positive half-axis. -/

namespace ChenSections.LowerSwitchedProofMajorantIntegral
open LowerSwitchedProofMajorant LowerSwitchedProofEnvelopeTails LowerSwitchedProofLongNumerics
open MeasureTheory Real Set Filter
open scoped Interval Topology
noncomputable section

def logShift (x : ℝ) := log (1+(x+2)/4)
def crossing (l : ℝ) := max (risingDecay/risingMass)
  (max (fallingDecay l/fallingMass l) (plateauDecay/plateauMass l))

structure Valid (l T : ℝ) : Prop where
  plateau : 243/16 < plateauEnd l
  pos : 0 < T
  rising : T ≤ risingDecay/risingMass
  falling : T ≤ fallingDecay l/fallingMass l
  middle : T ≤ plateauDecay/plateauMass l

private theorem weighted_on {l T a b : ℝ} (h : Valid l T) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => envelope l T x*logShift x) volume a b := by
  have he : IntervalIntegrable (envelope l T) volume a b := (antitone h.plateau.le h.pos).intervalIntegrable
  apply he.mul_continuousOn
  rw [Set.uIcc_of_le hab]
  intro t ht
  unfold logShift
  have hp : (0:ℝ) < 1+(t+2)/4 := by linarith [ht.1]
  exact (show ContinuousAt (fun t : ℝ => log (1+(t+2)/4)) t by fun_prop (disch := positivity)).continuousWithinAt

theorem truncated {l T R : ℝ} (h : Valid l T) (hR : crossing l ≤ R) :
    (∫ x in (0:ℝ)..R, envelope l T x) ≤ fullIntegral l T ∧
    (∫ x in (0:ℝ)..R, envelope l T x*logShift x) ≤ fullLogIntegral l T := by
  let F := envelope l T
  let B (x : ℝ) := branch risingMass risingDecay x+branch (fallingMass l) (fallingDecay l) x+
    branch (plateauMass l) plateauDecay x
  have hB := h.plateau
  have hp : 0 < plateauEnd l := by linarith
  have hm : 0 < plateauMass l := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hB)
  have h₁ := tail_costs h.pos (by norm_num [risingMass]) (by norm_num [risingDecay]) h.rising
    ((le_max_left _ _).trans hR)
  have h₂ := tail_costs h.pos (by unfold fallingMass; positivity) (by unfold fallingDecay; positivity) h.falling
    ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
  have h₃ := tail_costs h.pos hm (by norm_num [plateauDecay]) h.middle
    ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  have hTR : T ≤ R := h.rising.trans ((le_max_left _ _).trans hR)
  have hpiece (c d : ℝ) : ContinuousOn (branch c d) (Set.uIcc T R) := by
    intro x hx
    rw [Set.uIcc_of_le hTR] at hx
    have hx0 := h.pos.trans_le hx.1
    unfold branch
    exact (show ContinuousAt (fun x : ℝ => min (c/x) (d/x^2)) x by fun_prop (disch := positivity)).continuousWithinAt
  have hlog : ContinuousOn (fun x : ℝ => log (x/T)) (Set.uIcc T R) := by
    intro x hx; rw [Set.uIcc_of_le hTR] at hx
    have hx0 := h.pos.trans_le hx.1
    have hT := h.pos
    exact (show ContinuousAt (fun x : ℝ => log (x/T)) x by fun_prop (disch := positivity)).continuousWithinAt
  have hBI : ContinuousOn B (Set.uIcc T R) :=
    ((hpiece risingMass risingDecay).add (hpiece (fallingMass l) (fallingDecay l))).add (hpiece (plateauMass l) plateauDecay)
  have hFi (a b : ℝ) : IntervalIntegrable F volume a b := (antitone hB.le h.pos).intervalIntegrable
  have hmid (x) (hx : T ≤ x) : F x ≤ B x := by simp only [F,envelope,if_neg (not_lt.mpr hx)]; exact min_le_right _ _
  have hcap (x) : F x ≤ massCap l := by unfold F envelope; split <;> first | exact le_rfl | exact min_le_left _ _
  have hleft := intervalIntegral.integral_mono_on (μ:=volume) h.pos.le (hFi 0 T) intervalIntegrable_const
    (fun x _ => hcap x)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hleft
  have htail := intervalIntegral.integral_mono_on (μ:=volume) hTR (hFi T R)
    (show IntervalIntegrable B volume T R from hBI.intervalIntegrable) (fun x hx => hmid _ hx.1)
  have hInt : (∫ x in T..R, B x) ≤ tailIntegral T risingMass risingDecay+
      tailIntegral T (fallingMass l) (fallingDecay l)+tailIntegral T (plateauMass l) plateauDecay := by
    unfold B
    rw [intervalIntegral.integral_add ((hpiece _ _).intervalIntegrable.add (hpiece _ _).intervalIntegrable)
      (hpiece _ _).intervalIntegrable,intervalIntegral.integral_add (hpiece _ _).intervalIntegrable (hpiece _ _).intervalIntegrable]
    exact add_le_add (add_le_add h₁.1 h₂.1) h₃.1
  have hI : (∫ x in (0:ℝ)..R, F x) ≤ fullIntegral l T := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (hFi 0 T) (hFi T R)]
    unfold fullIntegral
    linarith only [hleft,htail,hInt]
  refine ⟨hI,?_⟩
  have hT0 : 0 ≤ logShift T := log_nonneg (by linarith [h.pos])
  have hlog0 (x) (hx : T ≤ x) : 0 ≤ log (x/T) := log_nonneg ((one_le_div h.pos).mpr hx)
  have hL (x) (hx : x ∈ Set.Icc 0 T) : F x*logShift x ≤ F x*logShift T := by
    apply mul_le_mul_of_nonneg_left _ (envelope_nonnegative hB.le h.pos x)
    apply log_le_log (by linarith [hx.1])
    linarith [hx.2]
  have hU (x) (hx : x ∈ Set.Icc T R) : F x*logShift x ≤ F x*logShift T+B x*log (x/T) := by
    have hx0 := h.pos.trans_le hx.1
    have harg : 1+(x+2)/4 ≤ (1+(T+2)/4)*(x/T) := by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ h.pos).mpr
      nlinarith [hx.1]
    have hz := log_le_log (by linarith : 0 < 1+(x+2)/4) harg
    rw [Real.log_mul (by linarith [h.pos] : 1+(T+2)/4≠0) (div_ne_zero hx0.ne' h.pos.ne')] at hz
    have hb := mul_le_mul_of_nonneg_right (hmid x hx.1) (hlog0 x hx.1)
    have hl := mul_le_mul_of_nonneg_left hz (envelope_nonnegative hB.le h.pos x)
    unfold logShift
    linarith only [hb,hl]
  have hleft' := intervalIntegral.integral_mono_on (μ:=volume) h.pos.le (weighted_on h le_rfl h.pos.le)
    ((hFi 0 T).mul_const _) hL
  have hright' := intervalIntegral.integral_mono_on (μ:=volume) hTR (weighted_on h h.pos.le hTR)
    (((hFi T R).mul_const _).add ((hBI.mul hlog).intervalIntegrable)) hU
  rw [intervalIntegral.integral_add ((hFi T R).mul_const _) ((hBI.mul hlog).intervalIntegrable),
    intervalIntegral.integral_mul_const] at hright'
  rw [intervalIntegral.integral_mul_const] at hleft'
  have hJ : (∫ x in T..R, B x*log (x/T)) ≤ tailLogIntegral T risingMass risingDecay+
      tailLogIntegral T (fallingMass l) (fallingDecay l)+tailLogIntegral T (plateauMass l) plateauDecay := by
    simp only [B,add_mul]
    have hb (c d : ℝ) : IntervalIntegrable (fun x => branch c d x * log (x/T)) volume T R :=
      ((hpiece c d).mul hlog).intervalIntegrable
    rw [intervalIntegral.integral_add ((hb risingMass risingDecay).add (hb (fallingMass l) (fallingDecay l))) (hb (plateauMass l) plateauDecay),
      intervalIntegral.integral_add (hb risingMass risingDecay) (hb (fallingMass l) (fallingDecay l))]
    exact add_le_add (add_le_add h₁.2 h₂.2) h₃.2
  rw [←intervalIntegral.integral_add_adjacent_intervals (weighted_on h le_rfl h.pos.le) (weighted_on h h.pos.le hTR)]
  have hh := mul_le_mul_of_nonneg_right hI hT0
  rw [←intervalIntegral.integral_add_adjacent_intervals (hFi 0 T) (hFi T R)] at hh
  unfold fullLogIntegral
  dsimp only [F,logShift,Pi.mul_apply] at hleft' hright' hh ⊢
  linarith only [hleft',hright',hh,hJ]

end
end ChenSections.LowerSwitchedProofMajorantIntegral
