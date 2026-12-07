import Section4.ArithmeticSieve

/-!
# Parity bridge for the ordinary sieve

For even `N`, membership in `primeCandidates N` includes coprimality with `N`
and therefore excludes the prime two. The prime candidate and its natural
complement are both odd. On such complements the all-prime sieve of
`ArithmeticSieve` is exactly the odd-prime sieve, with the same cutoff `z`.
In particular, the excluded small-prime interval remains `q ≤ z`.

No analytic estimate is asserted. The unit remains deleted by
`arithSieveCoefficient`, and no frozen module is changed.
-/

namespace Section4
open scoped BigOperators Classical
noncomputable section

/-- Every odd prime factor lies strictly above `z`. The cutoff is unchanged
from `SiftedComplement`; only the parity restriction is added. -/
def OddSiftedComplement (z : ℝ) (m : ℕ) : Prop :=
  ∀ q ∈ m.primeFactors, Odd q → z < (q : ℝ)

/-- An even target has no even prime candidate: coprimality excludes two. -/
theorem odd_of_mem_primeCandidates_of_even {N p : ℕ}
    (hN : Even N) (hp : p ∈ primeCandidates N) : Odd p := by
  obtain ⟨_, hpPrime, hpCoprime⟩ := Finset.mem_filter.mp hp
  apply hpPrime.odd_of_ne_two
  intro hpTwo
  subst p
  exact (Nat.not_even_iff_odd.mpr (Nat.coprime_two_left.mp hpCoprime)) hN

/-- The range condition supplies the bound needed for natural subtraction. -/
theorem odd_complement_of_mem_primeCandidates_of_even {N p : ℕ}
    (hN : Even N) (hp : p ∈ primeCandidates N) : Odd (N - p) := by
  have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  exact Nat.Even.sub_odd hpN.le hN (odd_of_mem_primeCandidates_of_even hN hp)

/-- Every actual prime factor of an odd natural number is odd. -/
theorem odd_primeFactor_of_odd {m q : ℕ} (hm : Odd m)
    (hq : q ∈ m.primeFactors) : Odd q := by
  apply (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two
  intro hqTwo
  apply hm.not_two_dvd_nat
  simpa only [hqTwo] using Nat.dvd_of_mem_primeFactors hq

/-- On odd integers, restricting the prime factors to odd ones changes nothing. -/
theorem siftedComplement_iff_oddSiftedComplement_of_odd {z : ℝ} {m : ℕ}
    (hm : Odd m) : SiftedComplement z m ↔ OddSiftedComplement z m := by
  constructor
  · intro h q hq _
    exact h q hq
  · intro h q hq
    exact h q hq (odd_primeFactor_of_odd hm hq)

/-- Divisor formulation matching the paper: no odd prime divisor is `≤ z`.
The nonzero hypothesis is needed because `Nat.primeFactors 0` is empty. -/
theorem oddSiftedComplement_iff_no_small_odd_prime_divisor {z : ℝ} {m : ℕ}
    (hm : m ≠ 0) : OddSiftedComplement z m ↔
      ¬ ∃ q : ℕ, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ z ∧ q ∣ m := by
  constructor
  · intro h
    rintro ⟨q, hq, hodd, hz, hdvd⟩
    exact (not_lt_of_ge hz) (h q (hq.mem_primeFactors hdvd hm) hodd)
  · intro h q hq hodd
    by_contra hz
    exact h ⟨q, Nat.prime_of_mem_primeFactors hq, hodd, le_of_not_gt hz,
      Nat.dvd_of_mem_primeFactors hq⟩

/-- The all-prime and odd-prime small sieves agree on actual prime complements
of even targets, with exactly the same real cutoff. -/
theorem siftedComplement_iff_oddSiftedComplement_of_even {z : ℝ} {N p : ℕ}
    (hN : Even N) (hp : p ∈ primeCandidates N) :
    SiftedComplement z (N - p) ↔ OddSiftedComplement z (N - p) :=
  siftedComplement_iff_oddSiftedComplement_of_odd
    (odd_complement_of_mem_primeCandidates_of_even hN hp)

/-- The frozen arithmetic coefficient can use the odd-prime sieve on these
indices. The unit-deletion condition and both correction counts are unchanged. -/
theorem arithSieveCoefficient_eq_odd_sifted_of_even {z y : ℝ} {N p : ℕ}
    (hN : Even N) (hp : p ∈ primeCandidates N) :
    arithSieveCoefficient z y (N - p) =
      if 2 ≤ N - p ∧ OddSiftedComplement z (N - p) then
        sieveCoefficient (mediumPrimeFactors z y (N - p)).card
          (repeatedPrimeFactors z (N - p)).card
      else 0 := by
  rw [arithSieveCoefficient, siftedComplement_iff_oddSiftedComplement_of_even hN hp]

/-- Three pairwise distinct primes give a genuinely squarefree natural number. -/
theorem TripleComplement.squarefree {m : ℕ} (hm : TripleComplement m) :
    Squarefree m := by
  obtain ⟨q, r, s, hq, hr, hs, hqr, hqs, hrs, rfl⟩ := hm
  have hqrC : q.Coprime r := (Nat.coprime_primes hq hr).mpr hqr
  have hqsC : q.Coprime s := (Nat.coprime_primes hq hs).mpr hqs
  have hrsC : r.Coprime s := (Nat.coprime_primes hr hs).mpr hrs
  exact (Nat.squarefree_mul (hqsC.mul_left hrsC)).mpr
    ⟨(Nat.squarefree_mul hqrC).mpr ⟨hq.squarefree, hr.squarefree⟩, hs.squarefree⟩

/-- A triple of distinct primes has no prime-square correction, for any cutoff. -/
theorem repeatedPrimeFactors_eq_empty_of_tripleComplement {z : ℝ} {m : ℕ}
    (hm : TripleComplement m) : repeatedPrimeFactors z m = ∅ :=
  repeatedPrimeFactors_eq_empty_of_squarefree hm.squarefree

/-- In particular the repeated-prime count in its ordinary coefficient is zero. -/
theorem card_repeatedPrimeFactors_eq_zero_of_tripleComplement {z : ℝ} {m : ℕ}
    (hm : TripleComplement m) : (repeatedPrimeFactors z m).card = 0 := by
  rw [repeatedPrimeFactors_eq_empty_of_tripleComplement hm, Finset.card_empty]

end
end Section4
