import ChenSections.LowerSwitchedProofDensity
import ChenSections.LowerSwitchedProofFullMoments

/-! Expansion of the averaged integrated long-column majorant against the
actual six retained conductor moments. -/

namespace ChenSections.LowerSwitchedProofBudget

open LowerSwitchedProof LowerSwitchedProofProjection LowerSwitchedProofCharacters
open LowerSwitchedProofConductors LowerSwitchedProofDeletion LowerSwitchedProofFullMoments
open LowerSwitchedProofDensity LowerSwitch
open scoped BigOperators Classical
noncomputable section

def nontrivial (N : ℕ) := (sievePrimes N).powerset.erase ∅

def normalizationProduct (N : ℕ) : ℝ := ∏ p ∈ omitted N, localSurvival p

def conductorWeight (N : ℕ) (f : Finset ℕ) (half : Bool) : ℝ :=
  ‖conductorCoefficient N f‖*((modulus f).totient:ℝ)*meanFactor half (modulus f)

theorem arithmeticMoment_as_sum (N : ℕ) (half : Bool) (k : ℕ) :
    arithmeticMoment N half k = normalizationProduct N * ∑ f ∈ nontrivial N,
      conductorWeight N f half * Real.log (modulus f:ℝ)^k := by
  unfold arithmeticMoment normalizationProduct nontrivial
  rw [←Finset.sum_filter]
  have he : ((sievePrimes N).powerset.filter (fun f => f.Nonempty)) = (sievePrimes N).powerset.erase ∅ := by
    ext f
    simp [Finset.nonempty_iff_ne_empty,and_comm]
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  have hs := Finset.mem_powerset.mp (Finset.mem_erase.mp hf).2
  have hvalid (p) (hp : p ∈ f) : p.Prime ∧ 3 ≤ p := by
    have hprime := (small_prime (hs hp)).1
    have h₃ : ∀ q ∈ headPrimes ∪ tailPrimes, 3 ≤ q := by decide +kernel
    rcases Finset.mem_union.mp (hs hp) with hh | ht
    · exact ⟨hprime,h₃ _ (Finset.mem_union_left _ (Finset.mem_filter.mp hh).1)⟩
    · exact ⟨hprime,h₃ _ (Finset.mem_union_right _ (Finset.mem_filter.mp ht).1)⟩
  rw [←mean_weight half k f hvalid]
  unfold conductorWeight
  ring

def longPolynomial (c d t : ℝ) : ℝ :=
  0.255*(c+d*t)^2+1.022*(c+d*t)*d+1.15*d^2

def familyBudget (N : ℕ) (c d shortMass shortSpacing : ℝ) : ℝ :=
  ∑ f ∈ nontrivial N,
    (shortMass*conductorWeight N f false + shortSpacing*conductorWeight N f true) *
      longPolynomial c d (Real.log (modulus f:ℝ))

private theorem weighted_polynomial (N : ℕ) (half : Bool) (c d : ℝ) :
    normalizationProduct N * (∑ f ∈ nontrivial N,
      conductorWeight N f half * longPolynomial c d (Real.log (modulus f:ℝ))) =
    majorantFromMoments c d (arithmeticMoment N half 0) (arithmeticMoment N half 1) (arithmeticMoment N half 2) := by
  unfold majorantFromMoments
  simp only [arithmeticMoment_as_sum,Finset.mul_sum]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f hf
  unfold longPolynomial
  ring

theorem familyBudget_eq (N : ℕ) (c d h b : ℝ) :
    normalizationProduct N * familyBudget N c d h b =
      h*majorantFromMoments c d (arithmeticMoment N false 0) (arithmeticMoment N false 1) (arithmeticMoment N false 2) +
      b*majorantFromMoments c d (arithmeticMoment N true 0) (arithmeticMoment N true 1) (arithmeticMoment N true 2) := by
  rw [←weighted_polynomial,←weighted_polynomial]
  unfold familyBudget
  simp only [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f hf
  ring

private theorem majorant_mono {c d x y z X Y Z : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) :
    majorantFromMoments c d x y z ≤ majorantFromMoments c d X Y Z := by
  unfold majorantFromMoments
  gcongr

theorem familyBudget_bound (N : ℕ) {c d h b : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hh : 0 ≤ h) (hb : 0 ≤ b) :
    normalizationProduct N * familyBudget N c d h b ≤ pieceBudget c d h b := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := six_arithmetic_moments N
  rw [familyBudget_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (majorant_mono hc hd h₀.le h₁.le h₂.le) hh)
    (mul_le_mul_of_nonneg_left (majorant_mono hc hd h₃.le h₄.le h₅.le) hb)

end
end ChenSections.LowerSwitchedProofBudget
