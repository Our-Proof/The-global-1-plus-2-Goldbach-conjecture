import CellNormalization
import CellTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

namespace SectionFour

/-- Deleting odd primes dividing N can only increase the sieve volume. -/
theorem Cell.allPrimeVolume_le (c : Cell) (N : ℕ) :
    (∏ p ∈ (Finset.Icc 3 ⌊c.sieveZ⌋₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)))
      ≤ c.sieveVolume N := by
  apply Finset.prod_le_prod_of_subset_of_le_one₀
  · intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  · intro p hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have h : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    exact sub_nonneg.mpr ((div_le_one (by linarith)).2 (by linarith))
  · intro p hp _
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have h : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

/-- Absorb the elementary error terms in the derivation of (1), throughout
the real half-line starting at the paper's finite cutoff. -/
theorem triangular_lower_order_error {L : ℝ} (hL : 42.83 ≤ L) :
    3*L^2 + 10*L + 30 ≤ (L/800) * Real.exp (L/2) := by
  have h16 : (65536 : ℝ) ≤ Real.exp 16 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 16
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  have hfactor : 0 ≤ L/2 - 16 + 1 := by linarith
  have hlinear : 4000*L ≤ Real.exp (L/2) := calc
    4000*L ≤ 65536 * (L/2-16+1) := by linarith
    _ ≤ Real.exp 16 * Real.exp (L/2-16) :=
      mul_le_mul h16 (Real.add_one_le_exp _) hfactor (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hscaled := mul_le_mul_of_nonneg_left hlinear (show 0 ≤ L/800 by linarith)
  nlinarith [mul_nonneg (show 0 ≤ L-42 by linarith) (show 0 ≤ L by linarith)]

/-- Passage from the pointwise arithmetic-progression estimate (1) to its
uniform normalized contribution (4) on an entire triangular-weight cell. -/
theorem Cell.triangular_progression_error {c : Cell} (htri : c.quadratic = false)
    (hc : c.Admissible) {N d : ℕ} (hN : 0 < N) (hx : c.Covers (Real.log N))
    {E H : ℝ} (hd : Real.log d ≤ H)
    (hAP : |E| ≤ Real.sqrt N * (max 6.254 (0.5375 * Real.log d) + Real.log N / 800))
    (hvolume : (c.volumeLower9 : ℝ)/10^9 ≤
      ∏ p ∈ (Finset.Icc 3 ⌊c.sieveZ⌋₊).filter Nat.Prime, (1 - 1/((p:ℝ)-1))) :
    |E| / c.normalization N ≤
      (2 * Real.exp (-((c.lo : ℝ)/256) / 2) / ((c.volumeLower9 : ℝ)/10^9)) *
        (max 6.254 (0.5375 * H) + ((c.hi : ℝ)/256) / 800) := by
  let F := max 6.254 (0.5375 * H) + ((c.hi : ℝ)/256) / 800
  let v := (c.volumeLower9 : ℝ)/10^9
  have hnr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hv : 0 < v := div_pos (by exact_mod_cast hc.2.2) (by norm_num)
  have hV := c.sieveVolume_pos N
  have hvV : v ≤ c.sieveVolume N := hvolume.trans (c.allPrimeVolume_le N)
  have hF : 0 ≤ F := add_nonneg ((by norm_num : (0:ℝ) ≤ 6.254).trans (le_max_left ..))
    (by positivity)
  have hsqrt := Real.sqrt_pos.mpr hnr
  have hcap : max 6.254 (0.5375 * Real.log d) + Real.log N / 800 ≤ F :=
    add_le_add (max_le_max_left _ (mul_le_mul_of_nonneg_left hd (by norm_num)))
      (div_le_div_of_nonneg_right hx.2 (by norm_num))
  have hinv : 1 / Real.sqrt N ≤ Real.exp (-((c.lo : ℝ)/256)/2) := by
    have h := Real.exp_le_exp.mpr (show -(Real.log N / 2) ≤ -((c.lo:ℝ)/256)/2 by linarith [hx.1])
    rwa [Real.exp_neg, Real.exp_half, Real.exp_log hnr, ← one_div] at h
  have hscale : 1 / Real.sqrt N / c.sieveVolume N ≤
      Real.exp (-((c.lo : ℝ)/256)/2) / v :=
    div_le_div₀ (by positivity) hinv hv hvV
  calc
    |E| / c.normalization N ≤ (Real.sqrt N * F) / c.normalization N :=
      div_le_div_of_nonneg_right (hAP.trans (mul_le_mul_of_nonneg_left hcap hsqrt.le))
        (c.normalization_pos hN).le
    _ = (1 / Real.sqrt N / c.sieveVolume N) * (2 * F) := by
      simp only [Cell.normalization,htri,Bool.false_eq_true,ite_false]
      field_simp
      nlinarith [Real.sq_sqrt hnr.le]
    _ ≤ _ := by
      calc
        _ ≤ (Real.exp (-((c.lo:ℝ)/256)/2) / v) * (2 * F) :=
          mul_le_mul_of_nonneg_right hscale (by positivity)
        _ = _ := by dsimp [F,v]; ring

end SectionFour
