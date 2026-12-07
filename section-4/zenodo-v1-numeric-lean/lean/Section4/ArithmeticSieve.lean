import Section4.WeightedComparison
import Mathlib.Data.Nat.Squarefree

/-!
# Arithmetic bridge for the ordinary Section 4 sieve coefficient

The finite sets below are the actual distinct prime factors of a natural
complement, not supplied abstract counts.  The repeated-prime correction
counts primes `q > z` such that `q^2 ∣ m`, once each, not their multiplicities.

The final coefficient deletes `m = 0, 1` and nonsifted complements. In particular,
the raw coefficient of the unit is one, whereas the coefficient used in sums
is zero. Any analytic estimate for an undeleted sum must account for this change.

The cutoff and the upper bound on `m` remain explicit hypotheses. This module
proves the arithmetic classification and its finite weighted consequence;
it does not prove an analytic sieve estimate.
-/

namespace Section4
open scoped BigOperators Classical
noncomputable section

/-- Every distinct prime factor of the complement lies strictly above `z`. -/
def SiftedComplement (z : ℝ) (m : ℕ) : Prop :=
  ∀ q ∈ m.primeFactors, z < (q : ℝ)

/-- Distinct prime divisors in the paper's half-open interval `(z,y]`. -/
def mediumPrimeFactors (z y : ℝ) (m : ℕ) : Finset ℕ :=
  mediumFactors m.primeFactors (fun q : ℕ => (q : ℝ)) z y

/-- Prime roots of square divisors above `z`, counted once each. -/
def repeatedPrimeFactors (z : ℝ) (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun q => z < (q : ℝ) ∧ q ^ 2 ∣ m)

/-- The actual untruncated coefficient `1 - k/2 - r`, before sifting/deletion. -/
def rawArithSieveCoefficient (z y : ℝ) (m : ℕ) : ℝ :=
  sieveCoefficient (mediumPrimeFactors z y m).card (repeatedPrimeFactors z m).card

/-- The coefficient used in finite sums: sift first and explicitly delete the unit.
Negative ordinary coefficients are retained; this is not a positive-part weight. -/
def arithSieveCoefficient (z y : ℝ) (m : ℕ) : ℝ :=
  if 2 ≤ m ∧ SiftedComplement z m then
    sieveCoefficient (mediumPrimeFactors z y m).card (repeatedPrimeFactors z m).card
  else 0

/-- This filter really counts all prime divisors in `(z,y]` when `m ≠ 0`. -/
theorem mem_mediumPrimeFactors_iff {z y : ℝ} {m q : ℕ} (hm : m ≠ 0) :
    q ∈ mediumPrimeFactors z y m ↔
      q.Prime ∧ q ∣ m ∧ z < (q : ℝ) ∧ (q : ℝ) ≤ y := by
  simp only [mediumPrimeFactors, mediumFactors, Finset.mem_filter,
    Nat.mem_primeFactors_of_ne_zero hm]
  tauto

/-- This filter really counts all prime square divisors above `z` when `m ≠ 0`. -/
theorem mem_repeatedPrimeFactors_iff {z : ℝ} {m q : ℕ} (hm : m ≠ 0) :
    q ∈ repeatedPrimeFactors z m ↔ q.Prime ∧ z < (q : ℝ) ∧ q ^ 2 ∣ m := by
  constructor
  · intro h
    rcases Finset.mem_filter.mp h with ⟨hq, hz, hsq⟩
    exact ⟨Nat.prime_of_mem_primeFactors hq, hz, hsq⟩
  · rintro ⟨hq, hz, hsq⟩
    have hdvd : q ∣ m := dvd_trans (by simp [pow_two]) hsq
    exact Finset.mem_filter.mpr ⟨hq.mem_primeFactors hdvd hm, hz, hsq⟩

/-- Equivalently, the repeated-prime correction tests the actual factorization
exponent for being at least two, but still counts each prime only once. -/
theorem mem_repeatedPrimeFactors_iff_factorization {z : ℝ} {m q : ℕ}
    (hm : m ≠ 0) :
    q ∈ repeatedPrimeFactors z m ↔
      q.Prime ∧ z < (q : ℝ) ∧ 2 ≤ m.factorization q := by
  rw [mem_repeatedPrimeFactors_iff hm]
  constructor
  · rintro ⟨hq, hz, hsq⟩
    exact ⟨hq, hz, (hq.pow_dvd_iff_le_factorization hm).mp hsq⟩
  · rintro ⟨hq, hz, hsq⟩
    exact ⟨hq, hz, (hq.pow_dvd_iff_le_factorization hm).mpr hsq⟩

/-- A sifted nonsquarefree integer has an actual prime-square correction. -/
theorem repeatedPrimeFactors_nonempty_of_not_squarefree {z : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hsift : SiftedComplement z m) (hsq : ¬ Squarefree m) :
    (repeatedPrimeFactors z m).Nonempty := by
  have hex : ∃ q, q.Prime ∧ q * q ∣ m := by
    by_contra hn
    apply hsq
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hdvd
    exact hn ⟨q, hq, hdvd⟩
  obtain ⟨q, hq, hdvd⟩ := hex
  have hm0 : m ≠ 0 := by omega
  have hmem : q ∈ m.primeFactors :=
    hq.mem_primeFactors (dvd_trans (dvd_mul_right q q) hdvd) hm0
  exact ⟨q, (mem_repeatedPrimeFactors_iff hm0).mpr
    ⟨hq, hsift q hmem, by simpa only [pow_two] using hdvd⟩⟩

/-- Squarefree integers have no repeated-prime corrections. -/
theorem repeatedPrimeFactors_eq_empty_of_squarefree {z : ℝ} {m : ℕ}
    (hsq : Squarefree m) : repeatedPrimeFactors z m = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  rcases Finset.mem_filter.mp hq with ⟨hmem, _, hpow⟩
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq) q
    (Nat.prime_of_mem_primeFactors hmem) (by simpa only [pow_two] using hpow)

theorem rawArithSieveCoefficient_le_one (z y : ℝ) (m : ℕ) :
    rawArithSieveCoefficient z y m ≤ 1 :=
  sieveCoefficient_le_one _ _

/-- No abstract correction count is assumed: a square divisor supplies it. -/
theorem rawArithSieveCoefficient_nonpos_of_not_squarefree {z y : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hsift : SiftedComplement z m) (hsq : ¬ Squarefree m) :
    rawArithSieveCoefficient z y m ≤ 0 := by
  exact finiteSieveCoefficient_nonpos_of_repeat _ _
    (repeatedPrimeFactors_nonempty_of_not_squarefree hm hsift hsq)

/-- The product of the actual distinct prime factors divides, hence is at most,
the positive natural complement. This does not require squarefreeness. -/
theorem primeFactors_real_prod_le {m : ℕ} (hm : 0 < m) :
    (∏ q ∈ m.primeFactors, (q : ℝ)) ≤ (m : ℝ) := by
  have hnat : (∏ q ∈ m.primeFactors, q) ≤ m :=
    Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have hreal : ((∏ q ∈ m.primeFactors, q : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hnat
  simpa only [Nat.cast_prod] using hreal

/-- For squarefree complements the prime-factor product is exactly `m`. -/
theorem primeFactors_real_prod_eq {m : ℕ} (hsq : Squarefree m) :
    (∏ q ∈ m.primeFactors, (q : ℝ)) = (m : ℝ) := by
  have hreal := congrArg (fun n : ℕ => (n : ℝ))
    (Nat.prod_primeFactors_of_squarefree hsq)
  simpa only [Nat.cast_prod] using hreal

/-- The finite cutoff now applies to the real prime factors of `m`. It already
rules out positive coefficients with four factors without assuming squarefree. -/
theorem rawArithSieveCoefficient_nonpos_of_four_primeFactors
    {z y b : ℝ} {m : ℕ} (hm : 2 ≤ m) (hz : 1 ≤ z) (hzy : z < y)
    (hsift : SiftedComplement z m) (hmexp : (m : ℝ) ≤ Real.exp b)
    (hcut : Real.exp b < z * y ^ 3) (hcard : 4 ≤ m.primeFactors.card) :
    rawArithSieveCoefficient z y m ≤ 0 := by
  apply finiteSieveCoefficient_nonpos_of_product_le_exp m.primeFactors
    (repeatedPrimeFactors z m) (fun q : ℕ => (q : ℝ))
    (by linarith) hzy ?_ hsift hcard (primeFactors_real_prod_le (by omega)) hmexp hcut
  intro q hq
  have hone : 1 ≤ q := (Nat.prime_of_mem_primeFactors hq).one_lt.le
  change (1 : ℝ) ≤ (q : ℝ)
  exact_mod_cast hone

/-- Positive raw coefficients force squarefreeness and at most three genuine
prime factors, rather than bounds on externally supplied counts. -/
theorem rawArithSieveCoefficient_pos_structure
    {z y b : ℝ} {m : ℕ} (hm : 2 ≤ m) (hz : 1 ≤ z) (hzy : z < y)
    (hsift : SiftedComplement z m) (hmexp : (m : ℝ) ≤ Real.exp b)
    (hcut : Real.exp b < z * y ^ 3) (hpos : 0 < rawArithSieveCoefficient z y m) :
    Squarefree m ∧ m.primeFactors.card ≤ 3 := by
  constructor
  · by_contra hsq
    exact (not_lt_of_ge
      (rawArithSieveCoefficient_nonpos_of_not_squarefree hm hsift hsq)) hpos
  · by_contra hcard
    have hfour : 4 ≤ m.primeFactors.card := by omega
    exact (not_lt_of_ge (rawArithSieveCoefficient_nonpos_of_four_primeFactors
      hm hz hzy hsift hmexp hcut hfour)) hpos

/-- Actual squarefree naturals with one, two or three distinct prime factors
are precisely in the required prime/semiprime/triple alternatives. -/
theorem squarefree_card_le_three_classification {m : ℕ}
    (hm : 2 ≤ m) (hsq : Squarefree m) (hcard : m.primeFactors.card ≤ 3) :
    GoodComplement m ∨ TripleComplement m := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hcardpos : 0 < m.primeFactors.card := Finset.card_pos.mpr hne
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hcases : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 ∨
      m.primeFactors.card = 3 := by omega
  rcases hcases with hcard1 | hcard2 | hcard3
  · obtain ⟨q, hset⟩ := Finset.card_eq_one.mp hcard1
    have hq : q.Prime := Nat.prime_of_mem_primeFactors
      (show q ∈ m.primeFactors by simp [hset])
    have heq : m = q := by simpa [hset] using hprod.symm
    exact Or.inl (Or.inl (heq.symm ▸ hq))
  · obtain ⟨q, r, hqr, hset⟩ := Finset.card_eq_two.mp hcard2
    have hq : q.Prime := Nat.prime_of_mem_primeFactors
      (show q ∈ m.primeFactors by simp [hset])
    have hr : r.Prime := Nat.prime_of_mem_primeFactors
      (show r ∈ m.primeFactors by simp [hset])
    have heq : m = q * r := by simpa [hset, hqr] using hprod.symm
    exact Or.inl (Or.inr ⟨q, r, hq, hr, hqr, heq⟩)
  · obtain ⟨q, r, s, hqr, hqs, hrs, hset⟩ := Finset.card_eq_three.mp hcard3
    have hq : q.Prime := Nat.prime_of_mem_primeFactors
      (show q ∈ m.primeFactors by simp [hset])
    have hr : r.Prime := Nat.prime_of_mem_primeFactors
      (show r ∈ m.primeFactors by simp [hset])
    have hs : s.Prime := Nat.prime_of_mem_primeFactors
      (show s ∈ m.primeFactors by simp [hset])
    have heq : m = q * r * s := by
      simpa [hset, hqr, hqs, hrs, mul_assoc] using hprod.symm
    exact Or.inr ⟨q, r, s, hq, hr, hs, hqr, hqs, hrs, heq⟩

@[simp] theorem arithSieveCoefficient_zero (z y : ℝ) :
    arithSieveCoefficient z y 0 = 0 := by simp [arithSieveCoefficient]

@[simp] theorem arithSieveCoefficient_one (z y : ℝ) :
    arithSieveCoefficient z y 1 = 0 := by simp [arithSieveCoefficient]

@[simp] theorem rawArithSieveCoefficient_one (z y : ℝ) :
    rawArithSieveCoefficient z y 1 = 1 := by
  simp [rawArithSieveCoefficient, mediumPrimeFactors, mediumFactors,
    repeatedPrimeFactors]

theorem arithSieveCoefficient_eq_raw {z y : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hsift : SiftedComplement z m) :
    arithSieveCoefficient z y m = rawArithSieveCoefficient z y m := by
  simp [arithSieveCoefficient, hm, hsift, rawArithSieveCoefficient]

theorem arithSieveCoefficient_le_one (z y : ℝ) (m : ℕ) :
    arithSieveCoefficient z y m ≤ 1 := by
  unfold arithSieveCoefficient
  split_ifs
  · exact sieveCoefficient_le_one _ _
  · norm_num

/-- The sifted coefficient needs no lower-bound hypothesis on `m`: the inactive
branch, including both zero and the unit, is automatically zero. -/
theorem arithSieveCoefficient_nonpos_of_not_squarefree
    {z y : ℝ} {m : ℕ} (hsq : ¬ Squarefree m) :
    arithSieveCoefficient z y m ≤ 0 := by
  by_cases hactive : 2 ≤ m ∧ SiftedComplement z m
  · rw [arithSieveCoefficient_eq_raw hactive.1 hactive.2]
    exact rawArithSieveCoefficient_nonpos_of_not_squarefree hactive.1 hactive.2 hsq
  · simp [arithSieveCoefficient, hactive]

theorem arithSieveCoefficient_nonpos_of_four_primeFactors
    {z y b : ℝ} {m : ℕ} (hz : 1 ≤ z) (hzy : z < y)
    (hmexp : (m : ℝ) ≤ Real.exp b) (hcut : Real.exp b < z * y ^ 3)
    (hcard : 4 ≤ m.primeFactors.card) : arithSieveCoefficient z y m ≤ 0 := by
  by_cases hactive : 2 ≤ m ∧ SiftedComplement z m
  · rw [arithSieveCoefficient_eq_raw hactive.1 hactive.2]
    exact rawArithSieveCoefficient_nonpos_of_four_primeFactors
      hactive.1 hz hzy hactive.2 hmexp hcut hcard
  · simp [arithSieveCoefficient, hactive]

/-- Positivity of the coefficient supplies the sifting and nonunit conditions,
and then the genuine squarefree, at-most-three-prime-factor structure. -/
theorem arithSieveCoefficient_pos_structure
    {z y b : ℝ} {m : ℕ} (hz : 1 ≤ z) (hzy : z < y)
    (hmexp : (m : ℝ) ≤ Real.exp b) (hcut : Real.exp b < z * y ^ 3)
    (hpos : 0 < arithSieveCoefficient z y m) :
    2 ≤ m ∧ SiftedComplement z m ∧ Squarefree m ∧ m.primeFactors.card ≤ 3 := by
  by_cases hactive : 2 ≤ m ∧ SiftedComplement z m
  · have hraw : 0 < rawArithSieveCoefficient z y m := by
      rwa [arithSieveCoefficient_eq_raw hactive.1 hactive.2] at hpos
    exact ⟨hactive.1, hactive.2, rawArithSieveCoefficient_pos_structure
      hactive.1 hz hzy hactive.2 hmexp hcut hraw⟩
  · simp [arithSieveCoefficient, hactive] at hpos

/-- Main arithmetic classification: every positive term is prime, a product of
two distinct primes, or a product of three pairwise distinct primes. -/
theorem arithSieveCoefficient_pos_classification
    {z y b : ℝ} {m : ℕ} (hz : 1 ≤ z) (hzy : z < y)
    (hmexp : (m : ℝ) ≤ Real.exp b) (hcut : Real.exp b < z * y ^ 3)
    (hpos : 0 < arithSieveCoefficient z y m) :
    GoodComplement m ∨ TripleComplement m := by
  obtain ⟨hm, _, hsq, hcard⟩ := arithSieveCoefficient_pos_structure hz hzy hmexp hcut hpos
  exact squarefree_card_le_three_classification hm hsq hcard

/-- The `hbad` obligation in `prime_weighted_deduction`, now proved for the
actual arithmetic coefficient instead of assumed as a classification premise. -/
theorem arithSieveCoefficient_nonpos_of_not_good_not_triple
    {z y b : ℝ} {m : ℕ} (hz : 1 ≤ z) (hzy : z < y)
    (hmexp : (m : ℝ) ≤ Real.exp b) (hcut : Real.exp b < z * y ^ 3)
    (hgood : ¬ GoodComplement m) (htriple : ¬ TripleComplement m) :
    arithSieveCoefficient z y m ≤ 0 := by
  by_contra hn
  have hpos : 0 < arithSieveCoefficient z y m := lt_of_not_ge hn
  rcases arithSieveCoefficient_pos_classification hz hzy hmexp hcut hpos with hg | ht
  · exact hgood hg
  · exact htriple ht

/-- A concrete ordinary-minus-positive-triple sum is bounded by the actual
weighted target. The analytic estimates for these two sums remain separate. -/
theorem arith_prime_weighted_deduction (quadratic : Bool) (N : ℕ)
    {z y b : ℝ} (hz : 1 ≤ z) (hzy : z < y)
    (hN : (N : ℝ) ≤ Real.exp b) (hcut : Real.exp b < z * y ^ 3) :
    (∑ p ∈ primeCandidates N, arithSieveCoefficient z y (N - p) *
      primeWeight quadratic N p) -
      (∑ p ∈ primeCandidates N, if TripleComplement (N - p) then
        max (arithSieveCoefficient z y (N - p)) 0 * primeWeight quadratic N p else 0) ≤
      desiredWeight quadratic N := by
  apply prime_weighted_deduction quadratic N (fun p => arithSieveCoefficient z y (N - p))
  · intro p _
    exact arithSieveCoefficient_le_one z y (N - p)
  · intro p _ hgood htriple
    apply arithSieveCoefficient_nonpos_of_not_good_not_triple hz hzy ?_ hcut hgood htriple
    exact le_trans (by exact_mod_cast Nat.sub_le N p) hN

end
end Section4
