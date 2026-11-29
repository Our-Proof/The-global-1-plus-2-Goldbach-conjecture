import ChenSections.LowerCounting

/-! The exceptional triples in Section 4, analytic-bounds.tex, (3).
The middle range assumes m < z*y³. A triple with all three factors above y
is possible here and receives the full switch weight. -/
namespace ChenSections.MiddleSwitch

open scoped BigOperators Classical
open ChenSections.LowerCounting

/-- Coefficient of a surviving complement in the ordinary sieve (3). -/
noncomputable def ordinary (m : ℕ) (y : ℝ) : ℝ :=
  1 - (mediumPrimes m y).card / 2 -
    ((m.primeFactors.filter (fun p => p*p ∣ m)).card : ℝ)

/-- A squarefree three-prime product with precisely k factors in (z,y],
on the surviving set where every factor exceeds z. -/
def triple (k m : ℕ) (y : ℝ) : Prop :=
  Squarefree m ∧ m.primeFactors.card = 3 ∧ (mediumPrimes m y).card = k

theorem triple_factors {k m : ℕ} {z y : ℝ}
    (hsurv : ∀ p ∈ m.primeFactors, z < (p : ℝ)) (h : triple k m y) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      z < (p : ℝ) ∧ z < (q : ℝ) ∧ z < (r : ℝ) ∧ m = p*q*r ∧
      (({p,q,r} : Finset ℕ).filter (fun s : ℕ => (s : ℝ) ≤ y)).card = k := by
  obtain ⟨hsq, hcard, hmedium⟩ := h
  obtain ⟨p, q, r, hpq, hpr, hqr, hfac⟩ := Finset.card_eq_three.mp hcard
  have hp : p ∈ m.primeFactors := by simp [hfac]
  have hq : q ∈ m.primeFactors := by simp [hfac]
  have hr : r ∈ m.primeFactors := by simp [hfac]
  refine ⟨p, q, r, Nat.prime_of_mem_primeFactors hp, Nat.prime_of_mem_primeFactors hq,
    Nat.prime_of_mem_primeFactors hr, hpq, hpr, hqr, hsurv p hp, hsurv q hq, hsurv r hr, ?_, ?_⟩
  · calc
      m = ∏ s ∈ m.primeFactors, s := (Nat.prod_primeFactors_of_squarefree hsq).symm
      _ = p*q*r := by simp [hfac, hpq, hpr, hqr, mul_assoc]
  · simpa [mediumPrimes,hfac] using hmedium

private theorem ordinary_squarefree {m : ℕ} (h : Squarefree m) (y : ℝ) :
    ordinary m y = 1 - (mediumPrimes m y).card / 2 := by
  have hempty : m.primeFactors.filter (fun p => p*p ∣ m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.squarefree_iff_prime_squarefree.mp h p (Nat.prime_of_mem_primeFactors hmem) hd
  simp [ordinary, hempty]

private theorem ordinary_nonsquarefree {m : ℕ} (hm : 0 < m) (h : ¬Squarefree m) (y : ℝ) :
    ordinary m y ≤ 0 := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hd⟩ := h
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_right p p) hd, hm.ne'⟩
  have hcard : 1 ≤ (m.primeFactors.filter (fun p => p*p ∣ m)).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hmem,hd⟩⟩
  have hr : (1 : ℝ) ≤ (m.primeFactors.filter (fun p => p*p ∣ m)).card := by exact_mod_cast hcard
  unfold ordinary
  linarith [Nat.cast_nonneg (mediumPrimes m y).card (α := ℝ)]

/-- Three large factors and any fourth surviving factor force m ≥ z*y³. -/
private theorem two_medium_of_four {m : ℕ} (hm : 0 < m) {z y : ℝ}
    (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hsurv : ∀ p ∈ m.primeFactors, z < (p : ℝ)) (hsize : (m : ℝ) < z*y^3)
    (hfour : 4 ≤ m.primeFactors.card) : 2 ≤ (mediumPrimes m y).card := by
  classical
  by_contra! hfew
  have hpart := card_partition m y
  obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq
    (s := largePrimes m y) (show 3 ≤ (largePrimes m y).card by omega)
  have hsp : s ⊆ m.primeFactors := hs.trans (Finset.filter_subset _ _)
  obtain ⟨p, hpm, hps⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < m.primeFactors.card by omega)
  have hsub : insert p s ⊆ m.primeFactors := Finset.insert_subset hpm hsp
  have hd := (Finset.prod_dvd_prod_of_subset (insert p s) m.primeFactors id hsub).trans
    (Nat.prod_primeFactors_dvd m)
  have hup := Nat.le_of_dvd hm hd
  have hprod : (p : ℝ) * (∏ q ∈ s, (q : ℝ)) ≤ m := by
    simpa [Finset.prod_insert hps] using
      (show (↑(∏ q ∈ insert p s, id q) : ℝ) ≤ m by exact_mod_cast hup)
  have hlarge : y^3 ≤ ∏ q ∈ s, (q : ℝ) := by
    have h := Finset.prod_le_prod₀ (s := s) (f := fun _ => y) (g := fun q : ℕ => (q : ℝ))
      (fun _ _ => hy) (fun q hq => (lt_of_not_ge (Finset.mem_filter.mp (hs hq)).2).le)
    simpa [hsc] using h
  exact hsize.not_ge ((mul_le_mul (hsurv p hpm).le hlarge (pow_nonneg hy _) (hz.trans (hsurv p hpm).le)).trans hprod)

theorem pointwise_switch_bound {m : ℕ} (hm : 2 ≤ m) {z y : ℝ}
    (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hsurv : ∀ p ∈ m.primeFactors, z < (p : ℝ)) (hsize : (m : ℝ) < z*y^3) :
    ordinary m y ≤ (if Squarefree m ∧ m.primeFactorsList.length ≤ 2 then (1:ℝ) else 0) +
      (if triple 0 m y then (1:ℝ) else 0) + (if triple 1 m y then (1/2:ℝ) else 0) := by
  classical
  by_cases hsq : Squarefree m
  · rw [ordinary_squarefree hsq]
    have homega := card_eq_omega hsq
    by_cases hgood : m.primeFactorsList.length ≤ 2
    · rw [ite_eq_left ⟨hsq,hgood⟩]
      split_ifs <;> linarith [Nat.cast_nonneg (mediumPrimes m y).card (α := ℝ)]
    · rw [ite_eq_right (fun h => hgood h.2), zero_add]
      by_cases hfour : 4 ≤ m.primeFactors.card
      · have hmed := two_medium_of_four (by omega : 0 < m) hz hy hsurv hsize hfour
        have hmed' : (2:ℝ) ≤ (mediumPrimes m y).card := by exact_mod_cast hmed
        split_ifs <;> linarith
      · have hthree : m.primeFactors.card = 3 := by omega
        rcases Nat.eq_zero_or_pos (mediumPrimes m y).card with h0 | hpos
        · have ht : triple 0 m y := ⟨hsq,hthree,h0⟩
          simp [h0, ht]; split_ifs <;> norm_num
        · by_cases h1 : (mediumPrimes m y).card = 1
          · have ht : triple 1 m y := ⟨hsq,hthree,h1⟩
            simp [h1,ht]; split_ifs <;> norm_num
          · have hmed : (2:ℝ) ≤ (mediumPrimes m y).card := by
              exact_mod_cast (show 2 ≤ (mediumPrimes m y).card by omega)
            split_ifs <;> linarith
  · have h := ordinary_nonsquarefree (by omega : 0 < m) hsq y
    split_ifs <;> linarith

/-- Eq. (3) on any nonnegatively weighted surviving set, after the unit and
the proper-prime-power summands have been charged separately. -/
theorem weighted_switch_bound (survivors : Finset ℕ) (w : ℕ → ℝ) {z y : ℝ}
    (hz : 0 ≤ z) (hy : 0 ≤ y) (hw : ∀ m ∈ survivors, 0 ≤ w m)
    (hm : ∀ m ∈ survivors, 2 ≤ m)
    (hsurv : ∀ m ∈ survivors, ∀ p ∈ m.primeFactors, z < (p : ℝ))
    (hsize : ∀ m ∈ survivors, (m : ℝ) < z*y^3) :
    ∑ m ∈ survivors, w m * ordinary m y ≤
      (∑ m ∈ survivors.filter (fun m => Squarefree m ∧ m.primeFactorsList.length ≤ 2), w m) +
      (∑ m ∈ survivors.filter (fun m => triple 0 m y), w m) +
      (∑ m ∈ survivors.filter (fun m => triple 1 m y), w m) / 2 := by
  classical
  calc
    _ ≤ ∑ m ∈ survivors, w m *
        ((if Squarefree m ∧ m.primeFactorsList.length ≤ 2 then (1:ℝ) else 0) +
         (if triple 0 m y then (1:ℝ) else 0) + (if triple 1 m y then (1/2:ℝ) else 0)) :=
      Finset.sum_le_sum fun m h => mul_le_mul_of_nonneg_left
        (pointwise_switch_bound (hm m h) hz hy (hsurv m h) (hsize m h)) (hw m h)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_filter, mul_ite, mul_one, mul_zero,
        div_eq_mul_inv, one_mul, Finset.sum_mul, ite_mul, zero_mul]

/-- The literal divisor-sum form of (3). Grouping the single-divisor and
prime-square charges by their surviving complement produces the score above. -/
theorem ordinary_score_identity (survivors : Finset ℕ) (w : ℕ → ℝ)
    {M : ℕ} {z y : ℝ} (hm : ∀ m ∈ survivors, 0 < m) (hM : ∀ m ∈ survivors, m ≤ M)
    (hsurv : ∀ m ∈ survivors, ∀ p ∈ m.primeFactors, z < (p : ℝ)) :
    (∑ m ∈ survivors, w m * ordinary m y) =
      divisibilityWeight survivors w 1 -
      (∑ p ∈ sievePrimes M z (fun p => (p : ℝ) ≤ y), divisibilityWeight survivors w p) / 2 -
      ∑ p ∈ sievePrimes M z (fun _ => True), divisibilityWeight survivors w (p*p) := by
  classical
  have doubleCount (primes : Finset ℕ) (f : ℕ → ℕ) :
      ∑ p ∈ primes, divisibilityWeight survivors w (f p) =
        ∑ m ∈ survivors, w m * ((primes.filter (fun p => f p ∣ m)).card : ℝ) := by
    unfold divisibilityWeight
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter]
    simp [mul_comm]
  have memSieve {m p : ℕ} (hmem : m ∈ survivors) (hd : p ∣ m) (P : ℕ → Prop) :
      p ∈ sievePrimes M z P ↔ p ∈ m.primeFactors ∧ P p := by
    simp only [sievePrimes, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => ⟨Nat.mem_primeFactors.mpr ⟨h.2.1, hd, (hm m hmem).ne'⟩, h.2.2.2⟩
    · intro h
      have hle := (Nat.le_of_dvd (hm m hmem) hd).trans (hM m hmem)
      exact ⟨by omega, Nat.prime_of_mem_primeFactors h.1, hsurv m hmem p h.1, h.2⟩
  rw [doubleCount _ (fun p => p), doubleCount _ (fun p => p*p)]
  simp only [divisibilityWeight, one_dvd, ite_true, div_eq_mul_inv, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hmem => ?_
  have med : (sievePrimes M z (fun p => (p : ℝ) ≤ y)).filter (fun p => p ∣ m) =
      mediumPrimes m y := by
    ext p
    by_cases hd : p ∣ m
    · simp [mediumPrimes, hd, memSieve hmem hd]
    · have hn : p ∉ m.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
      simp [mediumPrimes, hd, hn]
  have sqs : (sievePrimes M z (fun _ => True)).filter (fun p => p*p ∣ m) =
      m.primeFactors.filter (fun p => p*p ∣ m) := by
    ext p
    by_cases hd : p*p ∣ m
    · simp [hd, memSieve hmem ((dvd_mul_right p p).trans hd)]
    · simp [hd]
  rw [med, sqs]
  unfold ordinary
  ring

end ChenSections.MiddleSwitch
