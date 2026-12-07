import ChenSections.Manuscript
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ChenSections.Manuscript

/-- The published finite search and the lower analytic range overlap. -/
theorem finite_search_overlap : 42.83 ≤ Real.log (4000000000000000000 : ℝ) := by
  apply (Real.le_log_iff_exp_le (by norm_num)).2
  have hsmall := Real.quadratic_le_exp_of_nonneg (x := (0.17 : ℝ)) (by norm_num)
  have hbig : Real.exp 43 ≤ (2.7182818286 : ℝ)^43 := by
    rw [show (43:ℝ) = (43:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 43
  have hsplit : Real.exp 42.83 * Real.exp 0.17 = Real.exp 43 := by
    rw [← Real.exp_add]; norm_num
  have hcalc : (2.7182818286 : ℝ)^43 ≤
      4000000000000000000 * (1 + 0.17 + 0.17 ^ 2 / 2) := by norm_num
  exact le_of_mul_le_mul_right
    (hsplit.le.trans (hbig.trans (hcalc.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num)))))
    (Real.exp_pos _)

/-- The finite search supplies two primes. The missing middle-range input asks
for positivity of the manuscript's actual count of eligible complements. -/
theorem all_even_of_finite_and_middle
    (lower : LowerProposition) (upper : UpperProposition)
    (finite : ∀ N : ℕ, 4 ≤ N → N ≤ 4000000000000000000 → Even N →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N)
    (middle : ∀ N : ℕ, Even N → 43 < Real.log N → Real.log N < 4600 →
      0 < (countedPrimes N).card) :
    ∀ N : ℕ, 4 ≤ N → Even N → HasRepresentation N := by
  intro N hN he
  by_cases hfin : N ≤ 4000000000000000000
  · obtain ⟨p,q,hp,hq,hs⟩ := finite N hN hfin he
    exact ⟨p,q,hs.symm,hp,Or.inl hq⟩
  have hcast : (4000000000000000000 : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_not_ge hfin)
  have hlo := finite_search_overlap.trans (Real.log_le_log (by norm_num) hcast)
  by_cases hfirst : Real.log N ≤ 43
  · exact representation_of_lower lower N he hlo hfirst
  by_cases hlast : 4600 ≤ Real.log N
  · exact representation_of_upper upper N he hlast
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (middle N he (lt_of_not_ge hfirst) (lt_of_not_ge hlast))
  exact representation_of_mem hp

end ChenSections.Manuscript
