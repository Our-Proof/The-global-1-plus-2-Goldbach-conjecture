import ChenSections.SharedWindowsLongSharp
import ChenSections.SharedWindowsLongMonotone
import ChenSections.SharedWindowsApplied
import ChenSections.LowerSwitchedProofOuterPrime

namespace ChenSections.LongWindows

open Real Set Finset MeasureTheory LowerSwitchedProofOuter UpperSupportProof
noncomputable section

/-- The upper value 43 only enters after the change to the sum of the two
logarithms. The original finite prime columns retain their true L. -/
theorem sharp_le_outer {L u : ℝ} (hL : L≤43) (hu : 65/16 ≤ u) :
    sharpMass (L-u) ≤ sharpOuterTerm u / (129/2) := by
  let A := L-u
  let Y : ℝ := 243/16
  let K := fun v : ℝ => profile v*continuousKernel (43-u-v)
  have hA : A ≤ 39 := by dsimp [A]; linarith
  have hlen : A-2*Y ≤ 274/32 := by dsimp [A,Y]; linarith
  have hK : Continuous K := profile_continuous.mul (continuousKernel_continuous.comp (continuous_const.sub continuous_id))
  have hK0 (v : ℝ) (hv : 0 ≤ v) : 0 ≤ K v := mul_nonneg (profile_bounds hv).1 (continuousKernel_nonnegative _)
  have houter : sharpOuterTerm u/(129/2) = ∫ v in (0:ℝ)..(274/32), K v := by
    unfold sharpOuterTerm K profile kernelDensity
    ring
  rw [houter]
  by_cases hcut : 2*Y ≤ A
  · have hlen0 := sub_nonneg.mpr hcut
    have hcont : Continuous (fun w : ℝ => positiveProfile (A-w)*continuousKernel w) :=
      (positiveProfile_continuous.comp (continuous_const.sub continuous_id)).mul continuousKernel_continuous
    change sharpMass A ≤ _
    rw [sharp_convolution hcut hA]
    have hsub : (∫ w in 2*Y..A, positiveProfile (A-w)*continuousKernel w) =
        ∫ v in (0:ℝ)..(A-2*Y), profile v*continuousKernel (A-v) := by
      have h := intervalIntegral.integral_comp_sub_left (fun w => positiveProfile (A-w)*continuousKernel w)
        (a:=(0:ℝ)) (b:=A-2*Y) A
      rw [sub_zero,show A-(A-2*Y)=2*Y by ring] at h
      rw [←h]
      apply intervalIntegral.integral_congr; intro v hv
      rw [Set.uIcc_of_le hlen0] at hv
      dsimp only; rw [sub_sub_cancel,positiveProfile,max_eq_left hv.1]
    rw [hsub,←intervalIntegral.integral_add_adjacent_intervals (hK.intervalIntegrable 0 _) (hK.intervalIntegrable _ (274/32))]
    have hpoint (v : ℝ) (hv : v ∈ Set.Icc 0 (A-2*Y)) :
        profile v*continuousKernel (A-v) ≤ K v := by
      unfold K
      apply mul_le_mul_of_nonneg_left _ (profile_bounds hv.1).1
      apply continuousKernel_monotone
      · exact ⟨by change 2*Y≤A-v; linarith [hv.2],by linarith [hv.1]⟩
      · exact ⟨by change 2*Y≤43-u-v; have hAL : A ≤ 43-u := sub_le_sub_right hL _; linarith [hv.2],
          by linarith [hv.1]⟩
      · exact sub_le_sub_right (sub_le_sub_right hL _) _
    have hleft : Continuous (fun v => profile v*continuousKernel (A-v)) :=
      profile_continuous.mul (continuousKernel_continuous.comp (continuous_const.sub continuous_id))
    have hmono := intervalIntegral.integral_mono_on (μ:=volume) hlen0
      (hleft.intervalIntegrable _ _) (hK.intervalIntegrable _ _) hpoint
    apply hmono.trans
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hlen (fun v hv => hK0 v (hlen0.trans hv.1)))
  · rw [sharp_zero (le_of_not_ge hcut)]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun v hv => hK0 v hv.1)

theorem double_le_outer {L u : ℝ} (hL : L≤43) (hu : 65/16 ≤ u) :
    doubleIntegral (L-u) ≤ sharpOuterTerm u/(129/2)+0.1/(6*15.0875^2) :=
  (double_to_sharp _).trans (add_le_add (sharp_le_outer hL hu) le_rfl)

theorem principal_prime_rectangles (hpsi : IntegratedPsiBound) {L : ℝ} (hL0 : 0≤L) (hL : L≤43)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 65/16 < log q ∧ log q ≤ 12.625)
    (s t : ℕ → Finset ℕ)
    (hs : ∀ q ∈ Q, ∀ p ∈ s q, p.Prime ∧ 15.0875 ≤ log p ∧ log p < 24)
    (ht : ∀ q ∈ Q, ∀ p ∈ t q, p.Prime ∧ 15.0875 ≤ log p ∧ log p < 24) :
    (∑ q ∈ Q, (3*L/2)/(q:ℝ) * (∑ p ∈ s q, primeRampWeight p * ∑ r ∈ t q,
      primeRampWeight r * positiveProfile (L-log q-log p-log r))) < 0.169081 := by
  let P := fun q : ℕ => ∑ p ∈ s q, primeRampWeight p * ∑ r ∈ t q,
      primeRampWeight r * positiveProfile (L-log q-log p-log r)
  let E : ℝ := (129/2)*(0.1/(6*15.0875^2)+(0.5+0.5)*0.000030)
  have hw (p : ℕ) : 0 ≤ primeRampWeight p := div_nonneg (clippedRamp_bounds _ _).1 (Nat.cast_nonneg _)
  have hq (q : ℕ) (hq : q ∈ Q) : (3*L/2)/(q:ℝ)*P q ≤ sharpOuterTerm (log q)/q + E*(1/q) := by
    have hsmall := (hQ q hq).2.1
    have h := two_prime_replacements hpsi (show L-log q ≤ 39 by linarith) _ _ (hs q hq) (ht q hq)
    have hc := double_to_sharp (L-log q)
    have ho := sharp_le_outer hL hsmall.le
    have hP : 0 ≤ P q := sum_nonneg (fun p hp => mul_nonneg (hw p)
      (sum_nonneg fun r hr => mul_nonneg (hw r) (positiveProfile_nonneg _)))
    have himp : P q ≤ sharpOuterTerm (log q)/(129/2)+0.1/(6*15.0875^2)+(0.5+0.5)*0.000030 :=
      h.trans (add_le_add (hc.trans (add_le_add ho le_rfl)) le_rfl)
    have hmult := mul_le_mul (show 3*L/2 ≤ 129/2 by linarith) himp hP (by norm_num)
    have hq0 : 0<(q:ℝ) := by exact_mod_cast (hQ q hq).1.pos
    have hd := div_le_div_of_nonneg_right hmult hq0.le
    convert hd using 1 <;> first | rfl | (unfold E; ring) | ring
  have hsum := sum_le_sum hq
  rw [sum_add_distrib,←mul_sum] at hsum
  have ho := LowerSwitchedProofOuterPrime.sharp_outer_bound Q hQ
  have hwq := SharedWindows.both_short_windows (s:=Q) (fun q h =>
    ⟨(hQ q h).1,by linarith only [(hQ q h).2.1],(hQ q h).2.2⟩)
  have hE := mul_le_mul_of_nonneg_left hwq (show 0≤E by norm_num [E])
  apply lt_of_le_of_lt hsum
  apply lt_of_lt_of_le (add_lt_add_of_lt_of_le ho hE)
  norm_num [E]

end
end ChenSections.LongWindows
