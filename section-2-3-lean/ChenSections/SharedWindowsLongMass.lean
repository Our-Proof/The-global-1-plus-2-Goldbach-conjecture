import ChenSections.UpperSupportProof

namespace ChenSections.LongWindows

open Real Finset ChenSections.UpperSupportProof
noncomputable section

theorem continuous_long_mass : log (24/15.0875) ≤ 0.47 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 24/15.0875)).2
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.47) 4
  refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem powers {t : ℝ} (ht : 15.0875 ≤ t) :
    (exp t)^(-1/4:ℝ) ≤ 1/4 ∧ (exp t)^(-1/2:ℝ) ≤ 1/8 := by
  have h {k d : ℝ} (hk : 0 < k) (hd : 0 < d) (ht' : d ≤ t/k+1) :
      (exp t)^(-1/k) ≤ 1/d := by
    rw [rpow_def_of_pos (exp_pos _),log_exp,show t*(-1/k) = -(t/k) by ring, exp_neg]
    simpa only [one_div] using inv_anti₀ hd (ht'.trans (add_one_le_exp _))
  exact ⟨h (by norm_num) (by norm_num) (by linarith),
    h (by norm_num) (by norm_num) (by linarith)⟩

/-- The actual reciprocal mass of any prime column supported by the long ramp. -/
theorem prime_long_mass (hpsi : IntegratedPsiBound) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 15.0875 ≤ log p ∧ log p < 24) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ 0.5 := by
  have hsub : s ⊆ primeInterval (exp 15.0875) (exp 24) := by
    intro p hp
    obtain ⟨hpr,hl,hu⟩ := hs p hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    exact mem_primeInterval.mpr ⟨hpr, by simpa only [exp_log hp0] using exp_le_exp.mpr hl,
      by simpa only [exp_log hp0] using exp_lt_exp.mpr hu⟩
  have h₁ : (23:ℝ) ≤ exp 15.0875 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 15.0875) 3
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h := prime_harmonic_interval hpsi _ _ h₁ (exp_le_exp.mpr (by norm_num : (15.0875:ℝ) ≤ 24))
  have hl := powers (le_refl (15.0875:ℝ))
  have hu := powers (by norm_num : (15.0875:ℝ) ≤ 24)
  unfold harmonicErrorBudget at h
  rw [log_exp,log_exp] at h
  have hsum : (∑ p ∈ s, 1/(p:ℝ)) ≤ (∑ p ∈ primeInterval (exp 15.0875) (exp 24), 1/(p:ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by positivity)
  apply hsum.trans (h.trans ?_)
  calc
    _ ≤ 0.47 + ((0.44*(1/4)+0.36*(1/8))/15.0875 + (0.48*(1/4)+0.36*(1/8))/24) := by
      apply add_le_add continuous_long_mass
      apply add_le_add
      · exact div_le_div_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left hl.1 (by norm_num)) (mul_le_mul_of_nonneg_left hl.2 (by norm_num))) (by norm_num)
      · exact div_le_div_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left hu.1 (by norm_num)) (mul_le_mul_of_nonneg_left hu.2 (by norm_num))) (by norm_num)
    _ ≤ (0.5:ℝ) := by norm_num

end
end ChenSections.LongWindows
