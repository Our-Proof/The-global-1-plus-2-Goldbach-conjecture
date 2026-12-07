import OrdinaryProgression

namespace SectionFour

/-- Exact all-prime volume certificate for the cutoff used on the
smallest-margin cell (run 009) and other cells with the same cutoff. -/
theorem Cell.volumeLower_at_logZ_5_5 (c : Cell) (hz : c.logZ256 ≤ 1408)
    (hv : c.volumeLower9 ≤ 133110831) :
    (c.volumeLower9 : ℝ)/10^9 ≤
      ∏ p ∈ (Finset.Icc 3 ⌊c.sieveZ⌋₊).filter Nat.Prime, (1 - 1/((p:ℝ)-1)) := by
  have he11 : Real.exp 11 ≤ (2.7182818286 : ℝ)^11 := by
    rw [show (11:ℝ) = (11:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11
  have hsq : (Real.exp (11/2))^2 = Real.exp 11 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hexp : Real.exp (11/2) ≤ 250 := by nlinarith [he11, hsq]
  have hcut : ⌊c.sieveZ⌋₊ ≤ 250 := by
    apply Nat.floor_le_of_le
    have hz' : (c.logZ256 : ℝ) ≤ 1408 := by exact_mod_cast hz
    exact (Real.exp_le_exp.mpr (by linarith : (c.logZ256 : ℝ)/256 ≤ 11/2)).trans hexp
  have ratBound : (133110831 : ℚ)/10^9 ≤
      ∏ p ∈ (Finset.Icc 3 250).filter Nat.Prime, (1 - 1/((p:ℚ)-1)) := by decide +kernel
  have realBound := Rat.cast_le (K := ℝ) |>.mpr ratBound
  push_cast at realBound
  calc
    (c.volumeLower9 : ℝ)/10^9 ≤ (133110831 : ℝ)/10^9 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hv) (by norm_num)
    _ ≤ _ := realBound
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_le_one₀
      · intro p hp
        obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hcut⟩,hp⟩
      · intro p hp
        have hp3 : (3:ℝ) ≤ p := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        exact sub_nonneg.mpr ((div_le_one (by linarith)).2 (by linarith))
      · intro p hp _
        have hp3 : (3:ℝ) ≤ p := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

private def Table.checkWeakest : Table → Bool
  | .cell c => decide (c.budget = c.cost + 11896 → c.logZ256 ≤ 1408 ∧ c.volumeLower9 ≤ 133110831)
  | .join l r => l.checkWeakest && r.checkWeakest

private theorem Table.weakest_params {t : Table} (h : t.checkWeakest = true)
    {c : Cell} (hc : t.contains c) (hm : c.budget = c.cost + 11896) :
    c.logZ256 ≤ 1408 ∧ c.volumeLower9 ≤ 133110831 := by
  induction t with
  | cell row =>
    change row = c at hc
    subst c
    exact (of_decide_eq_true h) hm
  | join l r il ir =>
    simp only [Table.checkWeakest, Bool.and_eq_true] at h
    exact hc.elim (fun hmem => il h.1 hmem) (fun hmem => ir h.2 hmem)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem weakest_params_checked : records.checkWeakest = true := by decide +kernel

/-- Every option attaining the certificate's smallest conservative margin
has the required volume bound for its actual prime product. -/
theorem volumeLower_of_minimum_margin {c : Cell} (hm : records.contains c)
    (hmin : c.budget = c.cost + 11896) :
    (c.volumeLower9 : ℝ)/10^9 ≤
      ∏ p ∈ (Finset.Icc 3 ⌊c.sieveZ⌋₊).filter Nat.Prime, (1 - 1/((p:ℝ)-1)) := by
  obtain ⟨hz,hv⟩ := Table.weakest_params weakest_params_checked hm hmin
  exact c.volumeLower_at_logZ_5_5 hz hv

end SectionFour
