import CellNormalization
import CellTransfer
import ChenSections.MiddleSwitch
import ChenSections.RangeAssembly

namespace SectionFour

open scoped Classical
open ChenSections.Manuscript
open ChenSections.MiddleSwitch

/-- The quadratic weight on the early records and the linear weight on the
remaining records, in the prime variable of Section 4. -/
noncomputable def Cell.shape (c : Cell) (N t : ℕ) : ℝ :=
  let x := (t : ℝ) / N
  if c.quadratic then x * (1-x) else 1-x

noncomputable def Cell.primeWeight (c : Cell) (N t : ℕ) : ℝ :=
  Real.log t * c.shape N t

theorem Cell.shape_bounds (c : Cell) {N t : ℕ} (hN : 0 < N) (ht : t ≤ N) :
    0 ≤ c.shape N t ∧ c.shape N t ≤ (if c.quadratic then (1/4 : ℝ) else 1) := by
  let x : ℝ := (t : ℝ) / N
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hx' : x ≤ 1 := (div_le_one (by exact_mod_cast hN : 0 < (N : ℝ))).2 (by exact_mod_cast ht)
  change 0 ≤ (if c.quadratic then x*(1-x) else 1-x) ∧
    (if c.quadratic then x*(1-x) else 1-x) ≤ (if c.quadratic then 1/4 else 1)
  cases c.quadratic with
  | false => exact ⟨sub_nonneg.mpr hx', by dsimp; linarith⟩
  | true =>
    exact ⟨mul_nonneg hx (sub_nonneg.mpr hx'), by dsimp; nlinarith [sq_nonneg (x-1/2)]⟩

theorem Cell.primeWeight_nonneg (c : Cell) {N p : ℕ} (hp : p.Prime) (hle : p ≤ N) :
    0 ≤ c.primeWeight N p :=
  mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))
    (c.shape_bounds (hp.pos.trans_le hle) hle).1

/-- Surviving complements after removing the unit and proper prime powers on
the first summand. The logarithmic weight is applied to the prime N-m. -/
noncomputable def Cell.survivors (c : Cell) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun m => 2 ≤ m ∧ (N-m).Prime ∧ (N-m).Coprime N ∧
    ∀ p ∈ m.primeFactors, c.sieveZ < (p : ℝ)

noncomputable def Cell.ordinaryTotal (c : Cell) (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ m ∈ c.survivors N, w (N-m) * ordinary m c.sieveY

/-- Full charge for zero medium primes and half charge for one medium prime
among three distinct surviving factors of the complement. -/
noncomputable def Cell.tripleTotal (c : Cell) (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ m ∈ (c.survivors N).filter (fun m => triple 0 m c.sieveY), w (N-m)) +
  (∑ m ∈ (c.survivors N).filter (fun m => triple 1 m c.sieveY), w (N-m)) / 2

/-- The two analytic obligations, expressed on actual finite sums, with
the units and sieve cutoffs of the chosen record. -/
def Cell.SieveEstimates (c : Cell) (N : ℕ) (w : ℕ → ℝ) : Prop :=
  c.normalization N * (c.budget : ℝ) / 10^9 ≤ c.ordinaryTotal N w ∧
  c.tripleTotal N w ≤ c.normalization N * (c.principal : ℝ) / 10^9 +
    c.normalization N * (c.characters : ℝ) / 10^9 +
    c.normalization N * (c.endpoint : ℝ) / 10^9

/-- The same-cell ordinary estimate and switched estimate certify a positive
mass of prime or distinct-semiprime complements in the manuscript's count. -/
theorem Cell.countedPrimes_pos {c : Cell} {N : ℕ} {w : ℕ → ℝ}
    (hN : 0 < N) (hc : c.Valid) (ha : c.Admissible) (hlog : c.Covers (Real.log N))
    (hw : ∀ p : ℕ, p.Prime → p ≤ N → 0 ≤ w p) (h : c.SieveEstimates N w) :
    0 < (countedPrimes N).card := by
  have hcut := c.cutoffs_at ha hN hlog.2
  have hswitch := weighted_switch_bound (c.survivors N) (fun m => w (N-m))
    hcut.1.le (hcut.1.trans hcut.2.1).le
    (fun m hm => hw _ (Finset.mem_filter.mp hm).2.2.1 (Nat.sub_le ..))
    (fun m hm => (Finset.mem_filter.mp hm).2.1)
    (fun m hm => (Finset.mem_filter.mp hm).2.2.2.2)
    (fun m hm => by
      have hlt : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      exact (show (m : ℝ) < N by exact_mod_cast hlt).trans hcut.2.2)
  let good := (c.survivors N).filter (fun m => Squarefree m ∧ m.primeFactorsList.length ≤ 2)
  have hcomb : c.ordinaryTotal N w ≤ (∑ m ∈ good, w (N-m)) + c.tripleTotal N w := by
    simpa only [Cell.ordinaryTotal, good, Cell.tripleTotal, add_assoc] using hswitch
  have hscaled := Cell.scaled_margin_le hc (c.normalization_pos hN).le h.1
    (le_refl _) (le_refl _) (le_refl _)
    (show c.ordinaryTotal N w - _ - _ - _ ≤ ∑ m ∈ good, w (N-m) by linarith only [hcomb,h.2])
  have hsum : 0 < ∑ m ∈ good, w (N-m) :=
    (div_pos (mul_pos (c.normalization_pos hN) (by norm_num)) (by norm_num)).trans_le hscaled
  obtain ⟨m,hm⟩ : good.Nonempty := by
    by_contra hempty
    simp [Finset.not_nonempty_iff_eq_empty.mp hempty] at hsum
  obtain ⟨hmS, hsq, hlen⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmR,hm2,hp,_,_⟩ := Finset.mem_filter.mp hmS
  have hlt := Finset.mem_range.mp hmR
  have hsub : N - (N-m) = m := by omega
  refine Finset.card_pos.mpr ⟨N-m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,?_⟩⟩
  simpa only [hsub] using And.intro hm2 (And.intro hsq hlen)

/-- The high and low analytic ranges and finite binary verification combine
with two explicit estimates for every certified middle-range sieve cell. -/
theorem all_even_of_cell_estimates
    (lower : LowerProposition) (upper : UpperProposition)
    (finite : ∀ N : ℕ, 4 ≤ N → N ≤ 4000000000000000000 → Even N →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N)
    (estimates : ∀ N : ℕ, Even N → 43 < Real.log N → Real.log N < 4600 →
      ∀ c, records.contains c → c.Covers (Real.log N) → c.Valid → c.Admissible →
        c.SieveEstimates N (c.primeWeight N)) :
    ∀ N : ℕ, 4 ≤ N → Even N → HasRepresentation N := by
  apply all_even_of_finite_and_middle lower upper finite
  intro N he hlo hhi
  have hN : 0 < N := by
    by_contra! h
    have hz : N = 0 := by omega
    simp [hz] at hlo
    linarith
  obtain ⟨c, hm, hx, hv, ha⟩ := sectionFourCoverage_real (Real.log N) hlo.le hhi.le
  exact Cell.countedPrimes_pos hN hv ha hx (fun _ hp hle => c.primeWeight_nonneg hp hle)
    (estimates N he hlo hhi c hm hx hv ha)

end SectionFour
