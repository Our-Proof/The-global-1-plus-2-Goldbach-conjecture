import ChenSections.LowerOrdinaryProofBudget

/-! The elementary contour residues of the quadratic explicit formula
and their averaging on the first cell. -/

namespace ChenSections.LowerOrdinaryProof
open scoped BigOperators Classical
noncomputable section

def quadraticResidues (N : ℕ) (B : ℝ) : ℝ :=
  1+(Real.log N+7+5*B)/(N : ℝ)+(Real.log N+7+4*B)/(N : ℝ)^2+2/(N : ℝ)^3

theorem residues_lt_two {N : ℕ} (hN : 0 < N) (hlo : 42.83 ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ 43) {B : ℝ} (hB : B ≤ 1000) : quadraticResidues N B < 2 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsize : (65536 : ℝ) ≤ N := by
    by_contra! h
    have hc := Real.log_lt_log hn h
    rw [show (65536 : ℝ) = 2^16 by norm_num,Real.log_pow] at hc
    norm_num at hc
    linarith [Real.log_two_lt_d9]
  have hsq : (65536 : ℝ) ≤ (N : ℝ)^2 := hsize.trans (by nlinarith [mul_nonneg hn.le (show 0 ≤ (N : ℝ)-1 by linarith)])
  have hcu : (65536 : ℝ) ≤ (N : ℝ)^3 := hsq.trans (by
    nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (show 0 ≤ (N : ℝ)-1 by linarith)])
  have h1 : (Real.log N+7+5*B)/(N:ℝ) ≤ 5050/65536 :=
    (div_le_div_of_nonneg_right (by linarith : Real.log N+7+5*B≤5050) hn.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsize)
  have h2 : (Real.log N+7+4*B)/(N:ℝ)^2 ≤ 4050/65536 :=
    (div_le_div_of_nonneg_right (by linarith : Real.log N+7+4*B≤4050) (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq)
  have h3 : 2/(N:ℝ)^3 ≤ 2/65536 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hcu
  unfold quadraticResidues
  linarith

/-- The residues are affine in the zero sum. Therefore a bound on
the outer average of B suffices even before one has a uniform
individual bound for the family. -/
theorem averaged_contour_estimate {ι : Type*} (S : Finset ι) {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (error B : ι → ℝ) (bound : ℝ) (hb : bound ≤ 1000)
    (hcontour : ∀ i ∈ S, error i ≤ Real.sqrt N*B i + quadraticResidues N (B i))
    (hB : (∑ i ∈ S, B i) ≤ (S.card : ℝ)*bound) :
    (∑ i ∈ S, error i) ≤ (S.card : ℝ)*(Real.sqrt N*bound + 2) := by
  let slope := Real.sqrt N+5/(N:ℝ)+4/(N:ℝ)^2
  have hlin (b : ℝ) : Real.sqrt N*b+quadraticResidues N b = quadraticResidues N 0+slope*b := by
    unfold quadraticResidues slope
    ring
  have hs : 0 ≤ slope := by unfold slope; positivity
  have hr := residues_lt_two hN hlo hhi hb
  have h := Finset.sum_le_sum hcontour
  simp only [hlin, Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at h
  have h' := mul_le_mul_of_nonneg_left hB hs
  have h'' := mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg S.card)
  have hb' := congrArg (fun z : ℝ => (S.card : ℝ)*z) (hlin bound)
  linarith only [h,h',h'',hb']

end
end ChenSections.LowerOrdinaryProof
