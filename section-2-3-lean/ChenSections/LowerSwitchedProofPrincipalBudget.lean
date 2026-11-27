import ChenSections.LowerSwitchedProofPrincipal
import ChenSections.SharedWindowsLongPrincipal
import ChenSections.LowerSwitchedProofAssembly
import ChenSections.LowerSwitchedProofOuterPrime
import ChenSections.SharedWindowsApplied

/-! Assembly of the two genuine prime replacements, the two continuous ramp
shifts, and the certified short-prime quadrature. -/

namespace ChenSections.LowerSwitchedProofPrincipalBudget
open LowerSwitchedProofProjection LowerSwitchedProofPrincipal LowerSwitchedProofOuter LowerSwitchedProofOuterPrime
open LongWindows UpperSupportProof SharedWindows Real
open scoped BigOperators Classical
noncomputable section

theorem principal_from_double {N : ℕ} (hN : 0 < N) (hhi : log N ≤ 43) (hpsi : IntegratedPsiBound)
    (hramp : ∀ q ∈ outerPrimes N, doubleIntegral (log N-log q) ≤
      sharpOuterTerm (log q)/(129/2)+0.1/(6*15.0875^2)) :
    principalMass N ≤ 0.169081*((N:ℝ)/6) := by
  let err : ℝ := 0.1/(6*15.0875^2)+(0.5+0.5)*0.000030
  have hc (q) (hq : q ∈ outerPrimes N) :
      (∑ r ∈ innerPrimes N, rampReciprocal r * ∑ s ∈ innerPrimes N,
        rampReciprocal s*positiveProfile (log N-log q-log r-log s)) ≤ sharpOuterTerm (log q)/(129/2)+err := by
    have h := two_prime_replacements hpsi (A:=log N-log q)
      (by linarith [(outer_spec hq).2.1]) (innerPrimes N) (innerPrimes N)
      (fun _ h => inner_spec h) (fun _ h => inner_spec h)
    exact h.trans (by dsimp [err]; linarith only [hramp q hq])
  have hsum := Finset.sum_le_sum (fun q hq =>
    mul_le_mul_of_nonneg_left (hc q hq) (by positivity : 0 ≤ 1/(q:ℝ)))
  simp_rw [mul_add] at hsum
  rw [Finset.sum_add_distrib,←Finset.sum_mul] at hsum
  have he : (∑ q ∈ outerPrimes N, (1/(q:ℝ))*(sharpOuterTerm (log q)/(129/2))) =
      (∑ q ∈ outerPrimes N, sharpOuterTerm (log q)/(q:ℝ))/(129/2) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q _; ring
  rw [he] at hsum
  have hsharp := sharp_outer_bound (outerPrimes N) (fun _ h => outer_spec h)
  have hprime := both_short_windows (s:=outerPrimes N) (fun q h =>
    ⟨(outer_spec h).1,by linarith [(outer_spec h).2.1],(outer_spec h).2.2⟩)
  have herr := mul_le_mul_of_nonneg_right hprime (by norm_num [err]: 0 ≤ err)
  have hmargin : (0.161334:ℝ)/(129/2)+1.123*err ≤ 0.169081/(129/2) := by norm_num [err]
  have hcap := hsum.trans ((add_le_add (div_le_div_of_nonneg_right hsharp.le (by norm_num)) herr).trans hmargin)
  refine (principal_rectangle hN hhi).trans ?_
  have hh := mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ ((N:ℝ)/6)*(129/2))
  exact hh.trans_eq (by ring)

theorem principalMass_bound {N : ℕ} (hN : 0 < N) (hhi : log N ≤ 43) (hpsi : IntegratedPsiBound) :
    principalMass N ≤ 0.169081*((N:ℝ)/6) :=
  principal_from_double hN hhi hpsi (fun _ h => double_le_outer hhi (outer_spec h).2.1.le)

theorem sharp_charge_from_windows {N : ℕ} (hN : 0 < N) (hlo : 42.83 ≤ log N) (hhi : log N ≤ 43)
    (hpsi : IntegratedPsiBound)
    (first : LowerSwitchedProofLong.FirstLongColumnEstimate N)
    (second : LowerSwitchedProofLong.SecondLongColumnEstimate N) :
    LowerArithmetic.sharpSwitchedHalfCharge N ≤
      (0.169081*1.028068+0.00836+3.1/10^31)*(((N:ℝ)/6)*Manuscript.lowerProduct N) :=
  LowerSwitchedProofAssembly.sharp_charge hN hlo hhi (principalMass_bound hN hhi hpsi) first second

end
end ChenSections.LowerSwitchedProofPrincipalBudget
