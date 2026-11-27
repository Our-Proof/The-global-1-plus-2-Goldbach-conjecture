import ChenSections.LowerRowProofColumns
import ChenSections.LowerRowProofMertens
import ChenSections.UpperProduct
import Mathlib.Analysis.Real.Pi.Bounds

namespace ChenSections.LowerRowProof
open Real Set UpperProduct
noncomputable section

/-- The closed-endpoint estimate of Lee--Nosal, Corollary 1.3(5). -/
def LeeNosalReciprocalEstimate : Prop :=
  ∀ x : ℝ, 24.4 ≤ x →
    |(∑ p ∈ primesAtMost x, 1/(p:ℝ)) - log (log x) - meisselMertensConstant| ≤
      3 * log x / (8 * Real.pi * sqrt x)

private theorem mem_primes_exp (p : ℕ) (t : ℝ) :
    p ∈ primesAtMost (exp t) ↔ p.Prime ∧ log (p:ℝ) ≤ t := by
  simp only [primesAtMost, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (exp_pos _).le]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨hp,(Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr h⟩
  · rintro ⟨hp,h⟩
    exact ⟨(Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp h,hp⟩

theorem primeMass_primesAtMost {t T : ℝ} (h : t ≤ T) :
    primeMass (primesAtMost (exp T)) t = ∑ p ∈ primesAtMost (exp t), 1/(p:ℝ) := by
  unfold primeMass
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter,mem_primes_exp]
  exact ⟨fun hp => ⟨hp.1.1,hp.2⟩,fun hp => ⟨⟨hp.1,hp.2.trans h⟩,hp.2⟩⟩

theorem discrepancy_primesAtMost (hLN : LeeNosalReciprocalEstimate) {t T : ℝ}
    (ht : 65/16 ≤ t) (hT : t ≤ T) :
    |discrepancy (primesAtMost (exp T)) meisselMertensConstant t| ≤ rho t := by
  have he := ChenSections.LowerOrdinary.first_cell_cutoff.1.trans_le (Real.exp_le_exp.mpr ht)
  have hl := hLN (exp t) (by linarith)
  rw [Real.log_exp,← Real.exp_half] at hl
  unfold discrepancy rho
  rw [primeMass_primesAtMost hT,show -t/2 = -(t/2) by ring,Real.exp_neg]
  refine hl.trans ?_
  have hpi : 25 ≤ 8*Real.pi := by linarith [Real.pi_gt_d6]
  have htpos : 0 ≤ t := by linarith
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp
  nlinarith [mul_nonneg htpos (sub_nonneg.mpr hpi)]

/-- The two physical prime sums for any finite universe reaching the end
of both columns, using Corollary 1.3(5) in its published normalization. -/
theorem prime_columns_of_leeNosal (hLN : LeeNosalReciprocalEstimate) (T : ℝ) (hT : 43/2 ≤ T) :
    (firstRows.map (primeRowSum (primesAtMost (exp T)))).sum/2 < 0.80630 ∧
    (squareRows.map (primeRowSum (primesAtMost (exp T)))).sum < 0.00586 := by
  apply prime_columns_lt _ meisselMertensConstant
    (fun t ht => discrepancy_primesAtMost hLN ht.1 (ht.2.trans hT)) meisselMertensConstant_lt.le
  intro p hp
  have ht : ∀ p ∈ (2::smallPrimes).toFinset, p.Prime ∧ p ≤ 53 := by decide +kernel
  obtain ⟨hprime,hp53⟩ := ht p hp
  apply (mem_primes_exp p T).mpr
  refine ⟨hprime,(Real.log_le_iff_le_exp (by exact_mod_cast hprime.pos)).mpr ?_⟩
  have hcut := ChenSections.LowerOrdinary.first_cell_cutoff.1.le.trans
    (Real.exp_le_exp.mpr (show 65/16 ≤ T by linarith))
  exact (by exact_mod_cast hp53 : (p:ℝ) ≤ 53).trans hcut

end
end ChenSections.LowerRowProof
