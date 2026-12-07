import Section4.Bounds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Archimedean

/-!
# Section 4: the finite Euler product and positive normalization

The source uses primes `3 ≤ q ≤ z`, with the upper endpoint INCLUDED.
The product `eulerProduct N z` is the paper's `V_N(z)`: primes dividing `N`
are omitted. Equivalently their local density is zero, as proved below.
The cutoff is a real number. The natural floor only supplies a finite
ambient set; an exact membership theorem retains the real inequality.

These are finite-product and real-order results, not analytic lower bounds,
prime-sum estimates, or a verification of the numerical sieve program.
-/

namespace Section4

set_option autoImplicit false

open scoped BigOperators

/-- Odd primes at or below the real cutoff, expressed as prime numbers at least three. -/
noncomputable def oddPrimesUpTo (z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊z⌋₊ + 1)).filter
    (fun q => q.Prime ∧ 3 ≤ q ∧ (q : ℝ) ≤ z)

/-- The finite enumeration has exactly the source's inclusive real cutoff. -/
theorem mem_oddPrimesUpTo {q : ℕ} {z : ℝ} :
    q ∈ oddPrimesUpTo z ↔ q.Prime ∧ 3 ≤ q ∧ (q : ℝ) ≤ z := by
  classical
  simp only [oddPrimesUpTo, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.2), h⟩

/-- Primality and the lower endpoint really exclude the only even prime. -/
theorem odd_of_mem_oddPrimesUpTo {q : ℕ} {z : ℝ}
    (hq : q ∈ oddPrimesUpTo z) : Odd q := by
  obtain ⟨hp, hthree, _⟩ := mem_oddPrimesUpTo.mp hq
  apply hp.odd_of_ne_two
  intro htwo
  rw [htwo] at hthree
  norm_num at hthree

/-- The exact finite set of prime factors retained in `V_N(z)`. -/
noncomputable def sievingPrimes (N : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (oddPrimesUpTo z).filter (fun q => ¬ q ∣ N)

theorem mem_sievingPrimes {N q : ℕ} {z : ℝ} :
    q ∈ sievingPrimes N z ↔
      q.Prime ∧ 3 ≤ q ∧ (q : ℝ) ≤ z ∧ ¬ q ∣ N := by
  classical
  simp only [sievingPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hN⟩
    obtain ⟨hp, hthree, hz⟩ := mem_oddPrimesUpTo.mp hq
    exact ⟨hp, hthree, hz, hN⟩
  · rintro ⟨hp, hthree, hz, hN⟩
    exact ⟨mem_oddPrimesUpTo.mpr ⟨hp, hthree, hz⟩, hN⟩

theorem sievingPrimes_subset (N : ℕ) (z : ℝ) :
    sievingPrimes N z ⊆ oddPrimesUpTo z := by
  classical
  exact Finset.filter_subset _ _

/-- The real local factor; subtraction in the denominator is in `ℝ`, not `ℕ`. -/
noncomputable def sieveFactor (q : ℕ) : ℝ :=
  1 - 1 / ((q : ℝ) - 1)

/-- Every retained or all-odd-prime local factor is strictly positive. -/
theorem sieveFactor_pos {q : ℕ} (hq : 3 ≤ q) : 0 < sieveFactor q := by
  have hreal : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) - 1 := by linarith
  unfold sieveFactor
  exact sub_pos.mpr ((div_lt_one hden).mpr (by linarith))

/-- These factors are at most one, so deleting factors increases the product. -/
theorem sieveFactor_le_one {q : ℕ} (hq : 3 ≤ q) : sieveFactor q ≤ 1 := by
  have hreal : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) - 1 := by linarith
  have hdiv : 0 < (1 : ℝ) / ((q : ℝ) - 1) := div_pos zero_lt_one hden
  unfold sieveFactor
  linarith

/-- The local density `g_N(q) = 1_{q ∤ N} / (q - 1)` in the source. -/
noncomputable def sieveDensity (N q : ℕ) : ℝ :=
  if q ∣ N then 0 else 1 / ((q : ℝ) - 1)

/-- The actual finite Euler product `V_N(z)` from Section 2 and Section 4. -/
noncomputable def eulerProduct (N : ℕ) (z : ℝ) : ℝ :=
  ∏ q ∈ sievingPrimes N z, sieveFactor q

/-- The comparison product includes EVERY odd prime up to the same cutoff. -/
noncomputable def allOddPrimeProduct (z : ℝ) : ℝ :=
  ∏ q ∈ oddPrimesUpTo z, sieveFactor q

/-- Omitting divisors of `N` equals retaining them with zero local density. -/
theorem eulerProduct_eq_density_product (N : ℕ) (z : ℝ) :
    eulerProduct N z = ∏ q ∈ oddPrimesUpTo z, (1 - sieveDensity N q) := by
  classical
  unfold eulerProduct sievingPrimes
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro q _
  by_cases hq : q ∣ N <;> simp [sieveDensity, sieveFactor, hq]

/-- No nonemptiness assumption is needed: an empty Euler product is one. -/
theorem eulerProduct_pos (N : ℕ) (z : ℝ) : 0 < eulerProduct N z := by
  unfold eulerProduct
  apply Finset.prod_pos
  intro q hq
  exact sieveFactor_pos (mem_sievingPrimes.mp hq).2.1

theorem eulerProduct_le_one (N : ℕ) (z : ℝ) : eulerProduct N z ≤ 1 := by
  unfold eulerProduct
  apply Finset.prod_le_one
  · intro q hq
    exact (sieveFactor_pos (mem_sievingPrimes.mp hq).2.1).le
  · intro q hq
    exact sieveFactor_le_one (mem_sievingPrimes.mp hq).2.1

theorem allOddPrimeProduct_pos (z : ℝ) : 0 < allOddPrimeProduct z := by
  unfold allOddPrimeProduct
  apply Finset.prod_pos
  intro q hq
  exact sieveFactor_pos (mem_oddPrimesUpTo.mp hq).2.1

theorem allOddPrimeProduct_le_one (z : ℝ) : allOddPrimeProduct z ≤ 1 := by
  unfold allOddPrimeProduct
  apply Finset.prod_le_one
  · intro q hq
    exact (sieveFactor_pos (mem_oddPrimesUpTo.mp hq).2.1).le
  · intro q hq
    exact sieveFactor_le_one (mem_oddPrimesUpTo.mp hq).2.1

/-- The all-odd-prime product is a uniform lower bound, independent of `N`. -/
theorem allOddPrimeProduct_le_eulerProduct (N : ℕ) (z : ℝ) :
    allOddPrimeProduct z ≤ eulerProduct N z := by
  unfold allOddPrimeProduct eulerProduct
  apply Finset.prod_le_prod_of_subset_of_le_one (sievingPrimes_subset N z)
  · intro q hq
    exact (sieveFactor_pos (mem_oddPrimesUpTo.mp hq).2.1).le
  · intro q hq _
    exact sieveFactor_le_one (mem_oddPrimesUpTo.mp hq).2.1

/-- Instantiate the generic normalization lemma with the now-proved positive product. -/
theorem euler_normalization_pos (N : ℕ) (z : ℝ) {X : ℝ} (hX : 0 < X) :
    0 < X * eulerProduct N z :=
  normalization_scale_pos hX (eulerProduct_pos N z)

theorem triangular_euler_normalization_pos (N : ℕ) (z : ℝ) (hN : 0 < N) :
    0 < ((N : ℝ) / 2) * eulerProduct N z := by
  exact triangular_normalization_pos (by exact_mod_cast hN) (eulerProduct_pos N z)

theorem quadratic_euler_normalization_pos (N : ℕ) (z : ℝ) (hN : 0 < N) :
    0 < ((N : ℝ) / 6) * eulerProduct N z := by
  exact quadratic_normalization_pos (by exact_mod_cast hN) (eulerProduct_pos N z)

/-- Positive triangular normalization preserves and reflects positivity of any raw weight. -/
theorem triangular_euler_normalized_pos_iff
    (N : ℕ) (z : ℝ) (hN : 0 < N) {value : ℝ} :
    0 < value / (((N : ℝ) / 2) * eulerProduct N z) ↔ 0 < value :=
  normalized_pos_iff (triangular_euler_normalization_pos N z hN)

/-- Positive quadratic normalization preserves and reflects positivity of any raw weight. -/
theorem quadratic_euler_normalized_pos_iff
    (N : ℕ) (z : ℝ) (hN : 0 < N) {value : ℝ} :
    0 < value / (((N : ℝ) / 6) * eulerProduct N z) ↔ 0 < value :=
  normalized_pos_iff (quadratic_euler_normalization_pos N z hN)

/-- The variable-prefactor error bound missing from the elementary exponential comparison.

The hypothesis `2 ≤ a` is essential. This proof uses `1 + t ≤ exp t`, not calculus
or a numerical check, and therefore applies uniformly to every real `L ≥ a`.
-/
theorem mul_exp_neg_half_le_of_two_le
    {a L : ℝ} (ha : 2 ≤ a) (haL : a ≤ L) :
    L * Real.exp (-L / 2) ≤ a * Real.exp (-a / 2) := by
  have ha0 : 0 ≤ a := by linarith
  have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((L - a) / 2)) ha0
  have hnonneg : 0 ≤ (a - 2) * (L - a) :=
    mul_nonneg (by linarith) (by linarith)
  have hbase : L ≤ a * Real.exp ((L - a) / 2) := by nlinarith
  have hsum : (L - a) / 2 + -L / 2 = -a / 2 := by linarith
  calc
    L * Real.exp (-L / 2) ≤
        (a * Real.exp ((L - a) / 2)) * Real.exp (-L / 2) :=
      mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le
    _ = a * Real.exp (-a / 2) := by rw [mul_assoc, ← Real.exp_add, hsum]

end Section4
