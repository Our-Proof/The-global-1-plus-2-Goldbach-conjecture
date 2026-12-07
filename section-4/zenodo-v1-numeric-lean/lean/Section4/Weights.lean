import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The finite combinatorial part of the Section 4 sieve weights

Source: `work/upstream/section-4/analytic-bounds.tex`, lines 90–95, and
`work/Global_1_2.txt`, lines 2161–2179. The coefficient of a surviving
complement is `1 - k / 2 - r`: `k` counts DISTINCT prime divisors in `(z,y]`,
and `r` counts primes `q > z` for which `q^2` divides the complement.

This module proves the count algebra and a genuine finite-product cutoff.
The finite sets supplied to the algebra must still be identified with the
complete prime-divisor sets of the complement by a separate arithmetic bridge.
In particular, it does not identify them using `Nat.factorization`.

For four real factors, positivity of the cutoffs suffices. For an arbitrary
finite set with AT LEAST four factors, we additionally require every factor
to be at least one: extra positive factors smaller than one can otherwise
shrink the product. This extra hypothesis is automatic for natural primes.
-/

namespace Section4

/-- The ordinary-sieve coefficient. Both counts are natural numbers, but the
subtractions and division are in the reals, not truncated natural arithmetic. -/
noncomputable def sieveCoefficient (k r : ℕ) : ℝ :=
  1 - (k : ℝ) / 2 - (r : ℝ)

@[simp] theorem sieveCoefficient_zero_zero : sieveCoefficient 0 0 = 1 := by
  norm_num [sieveCoefficient]

@[simp] theorem sieveCoefficient_one_zero : sieveCoefficient 1 0 = (1 : ℝ) / 2 := by
  norm_num [sieveCoefficient]

@[simp] theorem sieveCoefficient_two_zero : sieveCoefficient 2 0 = 0 := by
  norm_num [sieveCoefficient]

@[simp] theorem sieveCoefficient_three_zero : sieveCoefficient 3 0 = -(1 : ℝ) / 2 := by
  norm_num [sieveCoefficient]

/-- In particular, the coefficient of every desired representation is at most one. -/
theorem sieveCoefficient_le_one (k r : ℕ) : sieveCoefficient k r ≤ 1 := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  dsimp [sieveCoefficient]
  linarith

/-- One repeated-prime correction already removes a full unit of weight. -/
theorem sieveCoefficient_nonpos_of_repeat (k r : ℕ) (hr : 1 ≤ r) :
    sieveCoefficient k r ≤ 0 := by
  have hk' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  dsimp [sieveCoefficient]
  linarith

/-- Two distinct prime divisors in `(z,y]` remove a full unit of weight. -/
theorem sieveCoefficient_nonpos_of_two_medium (k r : ℕ) (hk : 2 ≤ k) :
    sieveCoefficient k r ≤ 0 := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr' : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  dsimp [sieveCoefficient]
  linarith

theorem sieveCoefficient_nonpos (k r : ℕ) (h : 1 ≤ r ∨ 2 ≤ k) :
    sieveCoefficient k r ≤ 0 := by
  rcases h with hr | hk
  · exact sieveCoefficient_nonpos_of_repeat k r hr
  · exact sieveCoefficient_nonpos_of_two_medium k r hk

/-- A squarefree desired complement has at most two medium prime divisors.
This is a count statement; squarefreeness is represented here by `r = 0`. -/
theorem sieveCoefficient_desired_bounds (k : ℕ) (hk : k ≤ 2) :
    0 ≤ sieveCoefficient k 0 ∧ sieveCoefficient k 0 ≤ 1 := by
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  constructor
  · dsimp [sieveCoefficient]
    norm_num only [Nat.cast_zero, sub_zero]
    linarith
  · exact sieveCoefficient_le_one k 0

section FiniteWeights

variable {α : Type*}

/-- The finite set of factors in the half-open cutoff range `(z,y]`.
Indices in `s` are distinct; the application must identify them with distinct
prime divisors rather than repeated occurrences of the same prime. -/
noncomputable def mediumFactors (s : Finset α) (f : α → ℝ) (z y : ℝ) : Finset α := by
  classical
  exact s.filter (fun i => z < f i ∧ f i ≤ y)

/-- The coefficient on two supplied finite sets: medium prime divisors and
prime roots of square divisors above `z`, respectively. -/
noncomputable def finiteSieveCoefficient (medium repeated : Finset α) : ℝ :=
  sieveCoefficient medium.card repeated.card

theorem finiteSieveCoefficient_le_one (medium repeated : Finset α) :
    finiteSieveCoefficient medium repeated ≤ 1 :=
  sieveCoefficient_le_one medium.card repeated.card

theorem finiteSieveCoefficient_nonpos_of_repeat
    (medium repeated : Finset α) (hr : repeated.Nonempty) :
    finiteSieveCoefficient medium repeated ≤ 0 := by
  apply sieveCoefficient_nonpos_of_repeat
  exact hr.card_pos

theorem finiteSieveCoefficient_nonpos_of_two_medium
    (medium repeated : Finset α) (hk : 2 ≤ medium.card) :
    finiteSieveCoefficient medium repeated ≤ 0 :=
  sieveCoefficient_nonpos_of_two_medium medium.card repeated.card hk

/-- For a squarefree triple, the four possible medium counts give exactly
`1`, `1/2`, `0`, and `-1/2`. No multiplicity count is substituted for `card`.
The empty second set explicitly represents the absence of square divisors. -/
theorem finiteSieveCoefficient_squarefree_triple
    (factors medium : Finset α) (hthree : factors.card = 3)
    (hsub : medium ⊆ factors) :
    finiteSieveCoefficient medium ∅ =
      if medium.card = 0 then 1
      else if medium.card = 1 then (1 : ℝ) / 2
      else if medium.card = 2 then 0 else -(1 : ℝ) / 2 := by
  have hcard : medium.card ≤ 3 := by
    simpa only [hthree] using Finset.card_le_card hsub
  have hcases : medium.card = 0 ∨ medium.card = 1 ∨
      medium.card = 2 ∨ medium.card = 3 := by omega
  rcases hcases with h | h | h | h <;>
    norm_num [finiteSieveCoefficient, sieveCoefficient, h]

/-- In a survivor all factors already exceed `z`, so the medium set is exactly
its subset of factors at most `y`. -/
theorem mediumFactors_eq_filter_of_gt
    (s : Finset α) (f : α → ℝ) (z y : ℝ) (hgt : ∀ i ∈ s, z < f i) :
    mediumFactors s f z y = s.filter (fun i => f i ≤ y) := by
  classical
  ext i
  simp only [mediumFactors, Finset.mem_filter]
  constructor
  · rintro ⟨hi, _, hiy⟩
    exact ⟨hi, hiy⟩
  · rintro ⟨hi, hiy⟩
    exact ⟨hi, hgt i hi, hiy⟩

end FiniteWeights

section ProductCutoff

/-- The strict four-factor estimate. The distinguished first factor exceeds
`z`; the other three exceed `y`. No ordering of the factors is required. -/
theorem four_factor_product_gt
    {z y a b c d : ℝ} (hz : 0 < z) (hzy : z < y)
    (ha : z < a) (hb : y < b) (hc : y < c) (hd : y < d) :
    z * y ^ 3 < a * b * c * d := by
  have hy : 0 < y := hz.trans hzy
  have hb0 : 0 < b := hy.trans hb
  have hc0 : 0 < c := hy.trans hc
  have hbc : y * y < b * c := calc
    y * y < b * y := mul_lt_mul_of_pos_right hb hy
    _ < b * c := mul_lt_mul_of_pos_left hc hb0
  have hbcd : y ^ 3 < b * c * d := calc
    y ^ 3 = (y * y) * y := by ring
    _ < (b * c) * y := mul_lt_mul_of_pos_right hbc hy
    _ < (b * c) * d := mul_lt_mul_of_pos_left hd (mul_pos hb0 hc0)
  calc
    z * y ^ 3 < a * y ^ 3 := mul_lt_mul_of_pos_right ha (pow_pos hy 3)
    _ < a * (b * c * d) := mul_lt_mul_of_pos_left hbcd (hz.trans ha)
    _ = a * b * c * d := by ring

variable {α : Type*} [DecidableEq α]

/-- If at most one factor is at most `y`, choose one distinguished factor so
that every remaining factor is strictly greater than `y`. -/
private theorem exists_distinguished_factor
    (s : Finset α) (f : α → ℝ) (y : ℝ) (hs : s.Nonempty)
    (hsmall : (s.filter (fun i => f i ≤ y)).card ≤ 1) :
    ∃ a ∈ s, ∀ i ∈ s.erase a, y < f i := by
  classical
  by_cases hlow : ∃ a ∈ s, f a ≤ y
  · obtain ⟨a, ha, hay⟩ := hlow
    refine ⟨a, ha, ?_⟩
    intro i hi
    by_contra hnot
    have hiy : f i ≤ y := le_of_not_gt hnot
    have his : i ∈ s := (Finset.mem_erase.mp hi).2
    have hia : i = a := (Finset.card_le_one.mp hsmall) i
      (Finset.mem_filter.mpr ⟨his, hiy⟩) a (Finset.mem_filter.mpr ⟨ha, hay⟩)
    exact (Finset.mem_erase.mp hi).1 hia
  · obtain ⟨a, ha⟩ := hs
    refine ⟨a, ha, ?_⟩
    intro i hi
    exact lt_of_not_ge (fun hiy => hlow ⟨i, (Finset.mem_erase.mp hi).2, hiy⟩)

/-- A genuine finite-set cutoff, not an assumption of the desired product
inequality. Three factors above `y` are selected from the set after removing
one distinguished factor. The remaining factors cannot shrink the product
because `hone` requires them to be at least one. -/
theorem finset_product_gt_cutoff
    (s : Finset α) (f : α → ℝ) {z y : ℝ}
    (hz : 0 < z) (hzy : z < y)
    (hone : ∀ i ∈ s, 1 ≤ f i) (hgt : ∀ i ∈ s, z < f i)
    (hcard : 4 ≤ s.card)
    (hsmall : (s.filter (fun i => f i ≤ y)).card ≤ 1) :
    z * y ^ 3 < ∏ i ∈ s, f i := by
  classical
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, hlarge⟩ := exists_distinguished_factor s f y hs hsmall
  have herase : 3 ≤ (s.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq herase
  have htne : t.Nonempty := Finset.card_pos.mp (by omega)
  have hy : 0 < y := hz.trans hzy
  have hprod : y ^ 3 < ∏ i ∈ t, f i := by
    have h := Finset.prod_lt_prod_of_nonempty
      (f := fun _ : α => y) (g := f) (s := t)
      (fun _ _ => hy) (fun i hi => hlarge i (htsub hi)) htne
    simpa only [Finset.prod_const, htcard] using h
  have htpos : 0 < ∏ i ∈ t, f i := (pow_pos hy 3).trans hprod
  have hat : a ∉ t := by
    intro h
    exact (Finset.mem_erase.mp (htsub h)).1 rfl
  have hinsub : insert a t ⊆ s := by
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · subst i
      exact ha
    · exact (Finset.mem_erase.mp (htsub h)).2
  have hle : (∏ i ∈ insert a t, f i) ≤ ∏ i ∈ s, f i := by
    apply Finset.prod_le_prod_of_subset_of_one_le hinsub
    · intro i hi
      exact le_trans (by norm_num) (hone i (hinsub hi))
    · intro i hi _
      exact hone i hi
  calc
    z * y ^ 3 < z * (∏ i ∈ t, f i) := mul_lt_mul_of_pos_left hprod hz
    _ ≤ f a * (∏ i ∈ t, f i) :=
      mul_le_mul_of_nonneg_right (hgt a ha).le htpos.le
    _ = ∏ i ∈ insert a t, f i := (Finset.prod_insert hat).symm
    _ ≤ ∏ i ∈ s, f i := hle

/-- Natural prime factors satisfy the extra nonshrinking-factor hypothesis. -/
theorem prime_finset_product_gt_cutoff
    (s : Finset ℕ) {z y : ℝ} (hz : 0 < z) (hzy : z < y)
    (hprime : ∀ q ∈ s, Nat.Prime q) (hgt : ∀ q ∈ s, z < (q : ℝ))
    (hcard : 4 ≤ s.card)
    (hsmall : (s.filter (fun q : ℕ => (q : ℝ) ≤ y)).card ≤ 1) :
    z * y ^ 3 < ∏ q ∈ s, (q : ℝ) := by
  apply finset_product_gt_cutoff s (fun q : ℕ => (q : ℝ)) hz hzy
    ?_ hgt hcard hsmall
  intro q hq
  have hqone : 1 ≤ q := (hprime q hq).one_lt.le
  change (1 : ℝ) ≤ (q : ℝ)
  exact_mod_cast hqone

/-- With the paper's upper bound on the product, at least two factors must
be at most `y`. The proof derives the strict product contradiction. -/
theorem two_le_card_filter_of_product_le_exp
    (s : Finset α) (f : α → ℝ) {z y N b : ℝ}
    (hz : 0 < z) (hzy : z < y)
    (hone : ∀ i ∈ s, 1 ≤ f i) (hgt : ∀ i ∈ s, z < f i)
    (hcard : 4 ≤ s.card) (hprod : (∏ i ∈ s, f i) ≤ N)
    (hN : N ≤ Real.exp b) (hcut : Real.exp b < z * y ^ 3) :
    2 ≤ (s.filter (fun i => f i ≤ y)).card := by
  classical
  by_contra hnot
  have hsmall : (s.filter (fun i => f i ≤ y)).card ≤ 1 := by omega
  have hlarge := finset_product_gt_cutoff s f hz hzy hone hgt hcard hsmall
  exact (not_lt_of_ge ((hprod.trans hN).trans hcut.le)) hlarge

/-- The finite-product cutoff implies nonpositive sieve coefficient for
at least four distinct factors, even before using repeated-prime corrections.
Identifying `s` and `repeated` with complete arithmetic divisor sets and
proving `hprod` for those sets are separate obligations. -/
theorem finiteSieveCoefficient_nonpos_of_product_le_exp
    (s repeated : Finset α) (f : α → ℝ) {z y N b : ℝ}
    (hz : 0 < z) (hzy : z < y)
    (hone : ∀ i ∈ s, 1 ≤ f i) (hgt : ∀ i ∈ s, z < f i)
    (hcard : 4 ≤ s.card) (hprod : (∏ i ∈ s, f i) ≤ N)
    (hN : N ≤ Real.exp b) (hcut : Real.exp b < z * y ^ 3) :
    finiteSieveCoefficient (mediumFactors s f z y) repeated ≤ 0 := by
  apply finiteSieveCoefficient_nonpos_of_two_medium
  rw [mediumFactors_eq_filter_of_gt s f z y hgt]
  exact two_le_card_filter_of_product_le_exp s f hz hzy hone hgt hcard hprod hN hcut

end ProductCutoff

end Section4
