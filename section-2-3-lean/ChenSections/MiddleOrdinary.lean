import ChenSections.MiddleSwitch
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log

/-! Removing proper prime powers and the unit complement from the ordinary
von Mangoldt score of Section 4, equation (3). The loss is expressed in
unnormalized units so it applies to either smoothing in the verifier. -/
namespace ChenSections.MiddleOrdinary

open MiddleSwitch
open scoped ArithmeticFunction.vonMangoldt BigOperators Classical
noncomputable section

/-- The von Mangoldt mass of any set of proper powers up to N. Grouping by
the least prime factor bounds each fiber by the divisor sum of its largest
possible power, giving a single log N per root. -/
theorem proper_power_mass (S : Finset ℕ) {N : ℕ} (hN : 0 < N)
    (hS : ∀ n ∈ S, n ≤ N ∧ IsPrimePow n ∧ ¬n.Prime) :
    (∑ n ∈ S, Λ n) ≤ (N.sqrt : ℝ) * Real.log N := by
  let roots := (Finset.Icc 1 N.sqrt).filter Nat.Prime
  have maps {n} (hn : n ∈ S) : n.minFac ∈ roots := by
    obtain ⟨hle, hpow, hcomp⟩ := hS n hn
    have hp := Nat.minFac_prime hpow.ne_one
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_sqrt.mpr ?_⟩, hp⟩
    simpa only [← pow_two] using (Nat.minFac_sq_le_self hpow.pos hcomp).trans hle
  have chain (p : ℕ) (hp : p ∈ roots) :
      (∑ n ∈ S with n.minFac = p, Λ n) ≤ Real.log N := by
    have hprime := (Finset.mem_filter.mp hp).2
    have hsub : S.filter (fun n => n.minFac = p) ⊆ (p ^ Nat.log p N).divisors := by
      intro n hn
      obtain ⟨hn, heq⟩ := Finset.mem_filter.mp hn
      obtain ⟨hle,hpow,_⟩ := hS n hn
      have hid := hpow.minFac_pow_factorization_eq
      rw [heq] at hid
      refine Nat.mem_divisors.mpr ⟨?_, pow_ne_zero _ hprime.ne_zero⟩
      have hpowle : p ^ n.factorization p ≤ N := hid.trans_le hle
      exact hid ▸ pow_dvd_pow p (Nat.le_log_of_pow_le hprime.one_lt hpowle)
    calc
      _ ≤ ∑ n ∈ (p ^ Nat.log p N).divisors, Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ = Real.log ((p ^ Nat.log p N : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
      _ ≤ _ := Real.log_le_log (by exact_mod_cast pow_pos hprime.pos (Nat.log p N))
        (by exact_mod_cast Nat.pow_log_le_self p hN.ne')
  have hcard : (roots.card : ℝ) ≤ N.sqrt := by
    exact_mod_cast (show roots.card ≤ N.sqrt by
      simpa using Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Icc 1 N.sqrt)))
  calc
    _ = ∑ p ∈ roots, ∑ n ∈ S with n.minFac = p, Λ n :=
      (Finset.sum_fiberwise_of_maps_to (fun n hn => maps hn) _).symm
    _ ≤ ∑ _ ∈ roots, Real.log (N : ℝ) := Finset.sum_le_sum chain
    _ = (roots.card : ℝ) * Real.log N := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by exact_mod_cast hN))

def rawComplements (N : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range N).filter fun m => 1 ≤ m ∧ (N-m).Coprime N ∧
    ∀ p ∈ m.primeFactors, p ≠ 2 → z < (p : ℝ)

def primeComplements (N : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range N).filter fun m => 2 ≤ m ∧ (N-m).Prime ∧ (N-m).Coprime N ∧
    ∀ p ∈ m.primeFactors, z < (p : ℝ)

private theorem raw_prime_factors {N m : ℕ} {z : ℝ} (he : Even N)
    (hm : m ∈ rawComplements N z) : ∀ p ∈ m.primeFactors, z < (p : ℝ) := by
  obtain ⟨hr, _, hcop, hs⟩ := Finset.mem_filter.mp hm
  have hid := Nat.sub_sub_self (Finset.mem_range.mp hr).le
  simpa only [hid] using LowerCounting.survivor_prime_factors he (Nat.sub_le N m) hcop
    (by simpa only [hid] using hs)

private theorem prime_filter {N : ℕ} (he : Even N) (z : ℝ) :
    (rawComplements N z).filter (fun m => (N-m).Prime ∧ 2 ≤ m) = primeComplements N z := by
  ext m
  simp only [rawComplements, primeComplements, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hlt, hm1, hcop, hs⟩, hp, hm⟩
    exact ⟨hlt, hm, hp, hcop, raw_prime_factors he
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hm1, hcop, hs⟩)⟩
  · rintro ⟨hlt, hm, hp, hcop, hs⟩
    exact ⟨⟨hlt, by omega, hcop, fun p hh _ => hs p hh⟩, hp, hm⟩

def rawScore (N : ℕ) (z y : ℝ) (shape : ℕ → ℝ) : ℝ :=
  ∑ m ∈ rawComplements N z, (Λ (N-m) * shape (N-m)) * ordinary m y

/-- The three divisibility sums in equation (3) coincide with the raw score. -/
theorem rawScore_eq_divisibility {N : ℕ} (he : Even N) (z y : ℝ) (shape : ℕ → ℝ) :
    let D := LowerCounting.divisibilityWeight (rawComplements N z)
      (fun m => Λ (N-m) * shape (N-m))
    rawScore N z y shape = D 1 -
      (∑ p ∈ LowerCounting.sievePrimes N z (fun p => (p : ℝ) ≤ y), D p) / 2 -
      ∑ p ∈ LowerCounting.sievePrimes N z (fun _ => True), D (p*p) :=
  ordinary_score_identity _ _ (fun _ hm => (Finset.mem_filter.mp hm).2.1)
    (fun _ hm => (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).le)
    (fun _ hm => raw_prime_factors he hm)

private theorem ordinary_le_one (m : ℕ) (y : ℝ) : ordinary m y ≤ 1 := by
  unfold ordinary
  linarith [Nat.cast_nonneg (α := ℝ) (LowerCounting.mediumPrimes m y).card,
    Nat.cast_nonneg (α := ℝ) (m.primeFactors.filter (fun p => p*p ∣ m)).card]

/-- Deleting nonprime first summands and the unit complement from (3) costs
at most cap log N per possible root and one more such loss for the endpoint.
The cap is 1 for triangular smoothing and 1/4 for quadratic smoothing. -/
theorem rawScore_le_prime_add {N : ℕ} (hN : 0 < N) (he : Even N) (z y : ℝ)
    (shape : ℕ → ℝ) {cap : ℝ} (hc : 0 ≤ cap)
    (hs : ∀ t : ℕ, 0 < t → t < N → 0 ≤ shape t ∧ shape t ≤ cap) :
    rawScore N z y shape ≤
      (∑ m ∈ primeComplements N z, (Real.log (N-m : ℕ) * shape (N-m)) * ordinary m y) +
      cap * ((N.sqrt : ℝ) + 1) * Real.log N := by
  let S := rawComplements N z
  let T := S.filter fun m => IsPrimePow (N-m) ∧ ¬ (N-m).Prime
  have hlt {m} (hm : m ∈ S) : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have point (m : ℕ) (hm : m ∈ S) :
      (Λ (N-m) * shape (N-m)) * ordinary m y ≤
      (if (N-m).Prime ∧ 2 ≤ m then (Real.log (N-m : ℕ) * shape (N-m)) * ordinary m y else 0) +
      (if IsPrimePow (N-m) ∧ ¬(N-m).Prime then cap * Λ (N-m) else 0) +
      (if m = 1 then cap * Real.log N else 0) := by
    have hm1 : 1 ≤ m := (Finset.mem_filter.mp hm).2.1
    have hmN := hlt hm
    obtain ⟨hpos,hle⟩ := hs (N-m) (by omega) (by omega)
    have hbound : (Λ (N-m) * shape (N-m)) * ordinary m y ≤ cap * Λ (N-m) := by
      calc
        _ ≤ Λ (N-m) * shape (N-m) := mul_le_of_le_one_right
          (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hpos) (ordinary_le_one ..)
        _ ≤ _ := by rw [mul_comm cap]; exact mul_le_mul_of_nonneg_left hle ArithmeticFunction.vonMangoldt_nonneg
    have hend : 0 ≤ (if m = 1 then cap * Real.log N else 0) := by split <;> positivity
    by_cases hp : (N-m).Prime
    · have heq := ArithmeticFunction.vonMangoldt_apply_prime hp
      by_cases hm2 : 2 ≤ m
      · simpa [hp,hm2,heq] using hend
      · have hu : m = 1 := by omega
        have hb := mul_le_mul_of_nonneg_left (Real.log_le_log
          (show (0 : ℝ) < (N-m : ℕ) by exact_mod_cast hp.pos)
          (show ((N-m : ℕ) : ℝ) ≤ N by exact_mod_cast Nat.sub_le N m)) hc
        rw [heq] at hbound
        rw [ite_eq_right (fun hh => hm2 hh.2), ite_eq_right (fun hh => hh.2 hp), ite_eq_left hu, zero_add, zero_add]
        simpa only [heq] using hbound.trans hb
    · by_cases hpp : IsPrimePow (N-m)
      · simpa [hp,hpp] using hbound.trans (le_add_of_nonneg_right hend)
      · simpa [hp,hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp] using hend
  have powers : (∑ m ∈ T, Λ (N-m)) ≤ (N.sqrt : ℝ) * Real.log N := by
    rw [← Finset.sum_image (f := fun t => Λ t) (g := fun m => N-m) (s := T)
      (fun a ha b hb heq => by
        change N-a = N-b at heq
        have := hlt (Finset.mem_filter.mp ha).1
        have := hlt (Finset.mem_filter.mp hb).1
        omega)]
    apply proper_power_mass _ hN
    intro t ht
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨Nat.sub_le .., (Finset.mem_filter.mp hm).2⟩
  have pbound : (∑ m ∈ S, if IsPrimePow (N-m) ∧ ¬(N-m).Prime then cap * Λ (N-m) else 0)
      ≤ cap * ((N.sqrt : ℝ) * Real.log N) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left powers hc
  have unit : (∑ m ∈ S, if m = 1 then cap * Real.log N else 0) ≤ cap * Real.log N := by
    simp only [Finset.sum_ite_eq']
    split
    · exact le_rfl
    · exact mul_nonneg hc hlog
  have h := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib] at h
  rw [← Finset.sum_filter, show S.filter (fun m => (N-m).Prime ∧ 2 ≤ m) =
    primeComplements N z from prime_filter he z] at h
  unfold rawScore
  linarith only [h,pbound,unit]

end
end ChenSections.MiddleOrdinary
