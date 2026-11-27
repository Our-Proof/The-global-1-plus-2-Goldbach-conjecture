import ChenSections.SharedWindowsLongUniform
import ChenSections.SharedWindowsLongRectangle

namespace ChenSections.LongWindows

open Real Set Finset MeasureTheory ChenSections.UpperSupportProof
noncomputable section

def primeRampWeight (p : ℕ) : ℝ := clippedRamp 15.0875 (log p)/(p:ℝ)

def doubleIntegral (A : ℝ) := ∫ u in (15.0875:ℝ)..24, ∫ v in (15.0875:ℝ)..24,
  longDensity u*longDensity v*positiveProfile (A-u-v)

theorem two_prime_replacements (hpsi : IntegratedPsiBound) {A : ℝ} (hA : A ≤ 39)
    (s t : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 15.0875 ≤ log p ∧ log p < 24)
    (ht : ∀ p ∈ t, p.Prime ∧ 15.0875 ≤ log p ∧ log p < 24) :
    (∑ p ∈ s, primeRampWeight p * ∑ q ∈ t, primeRampWeight q * positiveProfile (A-log p-log q)) ≤
      doubleIntegral A + (0.5+0.5)*0.000030 := by
  let T : ℝ := 15.0875
  have hB : T ≤ 24 := by norm_num [T]
  have hT : 0 < T := by norm_num [T]
  have hweight (p : ℕ) : 0 ≤ primeRampWeight p := div_nonneg (clippedRamp_bounds _ _).1 (Nat.cast_nonneg _)
  have hcol (k : Finset ℕ) (hk : ∀ p ∈ k, p.Prime ∧ 15.0875 ≤ log p ∧ log p < 24)
      {u : ℝ} (hu : T ≤ u) :
      (∑ p ∈ k, primeRampWeight p * positiveProfile (A-u-log p)) ≤
      (∫ x in T..24, longDensity x*positiveProfile (A-u-x))+0.000030 := by
    have h := uniform_prime_column hpsi (show A-u≤24 by dsimp [T] at hu; linarith) k hk
    simpa only [primeRampWeight,div_mul_eq_mul_div] using h
  have hwMass : (∑ p ∈ s, primeRampWeight p) ≤ 0.5 :=
    (sum_le_sum (fun p hp => div_le_div_of_nonneg_right (clippedRamp_bounds _ _).2 (Nat.cast_nonneg _))).trans
      (prime_long_mass hpsi s hs)
  let B := fun p : ℕ => fun u : ℝ => primeRampWeight p*(longDensity u*positiveProfile (A-log p-u))
  have hBi (p : ℕ) : IntervalIntegrable (B p) volume T 24 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hB
    exact continuousOn_const.mul ((longDensity_cont hT).mul
      (positiveProfile_continuous.comp (continuous_const.sub continuous_id)).continuousOn)
  let K := fun u v : ℝ => longDensity u*longDensity v*positiveProfile (A-u-v)
  have hK : ContinuousOn (Function.uncurry K) ((Set.Icc T 24) ×ˢ (Set.Icc T 24)) := by
    have hρ := longDensity_cont (b:=24) hT
    exact ((hρ.comp continuousOn_fst (fun _ h => h.1)).mul
      (hρ.comp continuousOn_snd (fun _ h => h.2))).mul
        (positiveProfile_continuous.comp ((continuous_const.sub continuous_fst).sub continuous_snd)).continuousOn
  have hKi := rectangle_slice_integrable hB hB (rectangle_integrable hK)
  have hDi : IntervalIntegrable longDensity volume T 24 := (longDensity_cont hT).intervalIntegrable_of_Icc hB
  have hpoint (u : ℝ) (hu : u ∈ Set.Icc T 24) :
      (∑ p ∈ s, B p u) ≤ (∫ v in T..24, K u v) + longDensity u*0.000030 := by
    have h := mul_le_mul_of_nonneg_left (hcol s hs hu.1) (longDensity_nonneg (hT.le.trans hu.1))
    rw [mul_add,←intervalIntegral.integral_const_mul,Finset.mul_sum] at h
    convert h using 1
    · apply sum_congr rfl; intro p hp
      simp only [B,show A-log p-u = A-u-log p by ring]; ring
    · congr 1
      apply intervalIntegral.integral_congr; intro v hv
      dsimp [K]; ring
  have hsi (s' : Finset ℕ) : IntervalIntegrable (fun u => ∑ p ∈ s', B p u) volume T 24 := by
    induction s' using Finset.induction_on with
    | empty => simpa using (intervalIntegrable_zero (μ:=volume) (a:=T) (b:=24) : IntervalIntegrable (fun _ => (0:ℝ)) volume T 24)
    | insert p s' hp ih => simpa only [Finset.sum_insert hp] using (hBi p).add ih
  have hInt := intervalIntegral.integral_mono_on hB (hsi s)
    (hKi.add (hDi.mul_const (0.000030:ℝ))) hpoint
  rw [intervalIntegral.integral_add hKi (hDi.mul_const _),intervalIntegral.integral_mul_const] at hInt
  have hi₁ := sum_le_sum fun p (hp : p ∈ s) => mul_le_mul_of_nonneg_left (hcol t ht (hs p hp).2.1) (hweight p)
  simp_rw [mul_add,←intervalIntegral.integral_const_mul] at hi₁
  rw [sum_add_distrib,←Finset.sum_mul] at hi₁
  change _ ≤ (∑ p ∈ s, ∫ u in T..24, B p u) + (∑ p ∈ s, primeRampWeight p)*0.000030 at hi₁
  rw [←intervalIntegral.integral_finsetSum (fun p _ => hBi p)] at hi₁
  have h₁ := mul_le_mul_of_nonneg_right hwMass (by norm_num : (0:ℝ) ≤ 0.000030)
  have h₂ := mul_le_mul_of_nonneg_right longDensity_mass (by norm_num : (0:ℝ) ≤ 0.000030)
  unfold doubleIntegral
  change _ ≤ (∫ u in T..24, ∫ v in T..24, K u v) + _
  linarith only [hi₁,hInt,h₁,h₂]

end
end ChenSections.LongWindows
