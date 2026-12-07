import Section4.Representation
import Section4.Weights

/-!
The finite weighted comparison behind the removal of unwanted triples.
These results use the actual prime weight and desired count from Representation.
They do not assert any analytic estimate for the ordinary or switched sieve.
The complement classification and the analytic bounds are distinct obligations.
-/
namespace Section4
open scoped BigOperators Classical
noncomputable section

/-- Three pairwise distinct prime factors, the unwanted squarefree case. -/
def TripleComplement (m : ℕ) : Prop :=
  ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
    q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ m = q * r * s

/-- The actual prime indices used by both the sieve comparison and the target. -/
def primeCandidates (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p.Prime ∧ p.Coprime N)

/-- Both source weights are strictly positive at prime indices `p < N`. -/
theorem primeWeight_pos (quadratic : Bool) {N p : ℕ}
    (hp : p.Prime) (hpN : p < N) : 0 < primeWeight quadratic N p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_trans hp.pos hpN)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpN' : (p : ℝ) < N := by exact_mod_cast hpN
  have hratio : (p : ℝ) / N < 1 := (div_lt_one hN0).2 hpN'
  have hratio0 : (0 : ℝ) < (p : ℝ) / N := div_pos hp0 hN0
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  cases quadratic <;> simp only [primeWeight, Bool.false_eq_true, if_false, if_true]
  · exact mul_pos hlog (sub_pos.mpr hratio)
  · exact mul_pos (mul_pos hlog hratio0) (sub_pos.mpr hratio)

/-- The target is an indicator sum on precisely the ordinary prime indices. -/
theorem desiredWeight_eq_indicator (quadratic : Bool) (N : ℕ) :
    desiredWeight quadratic N =
      ∑ p ∈ primeCandidates N,
        if GoodComplement (N - p) then primeWeight quadratic N p else 0 := by
  rw [← Finset.sum_filter]
  simp only [primeCandidates, Finset.filter_filter, desiredWeight, and_assoc]

/-- A pointwise deduction: positive unwanted contributions are charged in full. -/
theorem weightedTerm_deduction (good triple : Prop) (c w : ℝ)
    (hw : 0 ≤ w) (hc : c ≤ 1)
    (hbad : ¬ good → ¬ triple → c ≤ 0) :
    c * w - (if triple then max c 0 * w else 0) ≤
      (if good then w else 0) := by
  by_cases hg : good <;> by_cases ht : triple
  · simp only [hg, ht, if_true]
    have hcw : c * w ≤ w := by simpa using mul_le_mul_of_nonneg_right hc hw
    have ht0 : 0 ≤ max c 0 * w := mul_nonneg (le_max_right _ _) hw
    linarith
  · simp only [hg, ht, if_true, if_false, sub_zero]
    simpa using mul_le_mul_of_nonneg_right hc hw
  · simp only [hg, ht, if_false, if_true]
    have hcw := mul_le_mul_of_nonneg_right (le_max_left c 0) hw
    linarith
  · simp only [hg, ht, if_false, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (hbad hg ht) hw

/-- Summing the pointwise deduction is valid without positivity of the
ordinary coefficients themselves. Negative coefficients are retained. -/
theorem finite_weighted_deduction {α : Type*} (indices : Finset α)
    (good triple : α → Prop) (coefficient weight : α → ℝ)
    (hw : ∀ i ∈ indices, 0 ≤ weight i)
    (hc : ∀ i ∈ indices, coefficient i ≤ 1)
    (hbad : ∀ i ∈ indices, ¬ good i → ¬ triple i → coefficient i ≤ 0) :
    (∑ i ∈ indices, coefficient i * weight i) -
      (∑ i ∈ indices, if triple i then max (coefficient i) 0 * weight i else 0) ≤
      ∑ i ∈ indices, if good i then weight i else 0 := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun i hi =>
    weightedTerm_deduction (good i) (triple i) (coefficient i) (weight i)
      (hw i hi) (hc i hi) (hbad i hi))

/-- Apply the genuine finite comparison to the prime count. The `hbad`
argument is the arithmetic sieve-classification obligation, not an analytic
bound and not an assumption of the desired representation. -/
theorem prime_weighted_deduction (quadratic : Bool) (N : ℕ) (coefficient : ℕ → ℝ)
    (hc : ∀ p ∈ primeCandidates N, coefficient p ≤ 1)
    (hbad : ∀ p ∈ primeCandidates N,
      ¬ GoodComplement (N - p) → ¬ TripleComplement (N - p) → coefficient p ≤ 0) :
    (∑ p ∈ primeCandidates N, coefficient p * primeWeight quadratic N p) -
      (∑ p ∈ primeCandidates N,
        if TripleComplement (N - p) then
          max (coefficient p) 0 * primeWeight quadratic N p else 0) ≤
      desiredWeight quadratic N := by
  rw [desiredWeight_eq_indicator]
  apply finite_weighted_deduction _ _ _ _ _ _ hc hbad
  intro p hp
  obtain ⟨hpRange, hpPrime, _⟩ := Finset.mem_filter.mp hp
  exact (primeWeight_pos quadratic hpPrime (Finset.mem_range.mp hpRange)).le

end
end Section4
