import BetaZero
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

/-- A uniform bound for the reciprocal square-root factor on a closed cell. -/
theorem Cell.inverse_sqrt_le {c : Cell} {N : ℕ} (hn : 0 < N) (hx : c.Covers (Real.log N)) :
    1 / Real.sqrt N ≤ Real.exp (-((c.lo : ℝ)/256) / 2) := by
  have h := Real.exp_le_exp.mpr (show -(Real.log N / 2) ≤ -((c.lo:ℝ)/256)/2 by linarith [hx.1])
  rwa [Real.exp_neg, Real.exp_half, Real.exp_log (by exact_mod_cast hn), ← one_div] at h

/-- Normalizing a square-root error uses a denominator of N/2 or N/6 as
selected by the cell, and the same all-prime volume entered in the record. -/
theorem Cell.normalized_sqrt_error {c : Cell} (hc : c.Admissible) {N : ℕ}
    (hN : 0 < N) (hx : c.Covers (Real.log N)) {E F : ℝ} (hF : 0 ≤ F)
    (hE : |E| ≤ Real.sqrt N * F)
    (hvolume : (c.volumeLower9 : ℝ)/10^9 ≤
      ∏ p ∈ (Finset.Icc 3 ⌊c.sieveZ⌋₊).filter Nat.Prime, (1 - 1/((p:ℝ)-1))) :
    |E| / c.normalization N ≤
      ((if c.quadratic then 6 else 2) * Real.exp (-((c.lo : ℝ)/256)/2) /
        ((c.volumeLower9 : ℝ)/10^9)) * F := by
  let v := (c.volumeLower9 : ℝ)/10^9
  let D : ℝ := if c.quadratic then 6 else 2
  have hD : 0 < D := by dsimp [D]; split <;> norm_num
  have hnr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hv : 0 < v := div_pos (by exact_mod_cast hc.2.2) (by norm_num)
  have hV := c.sieveVolume_pos N
  have hsqrt := Real.sqrt_pos.mpr hnr
  have hscale : 1 / Real.sqrt N / c.sieveVolume N ≤ Real.exp (-((c.lo : ℝ)/256)/2) / v :=
    div_le_div₀ (by positivity) (c.inverse_sqrt_le hN hx) hv (hvolume.trans (c.allPrimeVolume_le N))
  calc
    |E| / c.normalization N ≤ Real.sqrt N * F / c.normalization N :=
      div_le_div_of_nonneg_right hE (c.normalization_pos hN).le
    _ = (1 / Real.sqrt N / c.sieveVolume N) * (D * F) := by
      change Real.sqrt N * F / ((N / D) * c.sieveVolume N) = _
      field_simp
      nlinarith [Real.sq_sqrt hnr.le]
    _ ≤ _ := by
      calc
        _ ≤ (Real.exp (-((c.lo:ℝ)/256)/2) / v) * (D * F) :=
          mul_le_mul_of_nonneg_right hscale (mul_nonneg hD.le hF)
        _ = _ := by dsimp [D,v]; ring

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
  have hF : 0 ≤ F := add_nonneg ((by norm_num : (0:ℝ) ≤ 6.254).trans (le_max_left ..))
    (by positivity)
  have hcap : max 6.254 (0.5375 * Real.log d) + Real.log N / 800 ≤ F :=
    add_le_add (max_le_max_left _ (mul_le_mul_of_nonneg_left hd (by norm_num)))
      (div_le_div_of_nonneg_right hx.2 (by norm_num))
  simpa only [htri, Bool.false_eq_true, ite_false] using c.normalized_sqrt_error hc hN hx hF
    (hAP.trans (mul_le_mul_of_nonneg_left hcap (Real.sqrt_nonneg _))) hvolume

/-- Quadratic-weight counterpart in Section 4.9. B bounds the zero contribution
per square root of N, and the explicit elementary errors are in unscaled units. -/
theorem Cell.quadratic_progression_error {c : Cell} (hquad : c.quadratic = true)
    (hc : c.Admissible) {N : ℕ} (hN : 0 < N) (hx : c.Covers (Real.log N))
    {E B : ℝ} (hB : 0 ≤ B)
    (hAP : |E| ≤ Real.sqrt N * B + (3 * (Real.log N)^2 + 30 * Real.log N + 50))
    (hvolume : (c.volumeLower9 : ℝ)/10^9 ≤
      ∏ p ∈ (Finset.Icc 3 ⌊c.sieveZ⌋₊).filter Nat.Prime, (1 - 1/((p:ℝ)-1))) :
    let a := (c.lo : ℝ) / 256
    let b := (c.hi : ℝ) / 256
    |E| / c.normalization N ≤ (6 * Real.exp (-a/2) / ((c.volumeLower9:ℝ)/10^9)) *
      (B + (3*b^2 + 30*b + 50) * Real.exp (-a/2)) := by
  intro a b
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hb : Real.log (N:ℝ) ≤ b := hx.2
  have hbs : (Real.log (N:ℝ))^2 ≤ b^2 := pow_le_pow_left₀ hlog hb 2
  let P := 3*b^2 + 30*b + 50
  have hb0 := hlog.trans hb
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hpN : 3*(Real.log N)^2 + 30*Real.log N + 50 ≤ P := by dsimp [P]; linarith
  have hs := Real.sqrt_pos.mpr (show 0 < (N:ℝ) by exact_mod_cast hN)
  have hfrac : P / Real.sqrt N ≤ P * Real.exp (-a/2) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using c.inverse_sqrt_le hN hx) hp
  have hE : |E| ≤ Real.sqrt N * (B + P * Real.exp (-a/2)) := by
    have hrest := (div_le_iff₀ hs).mp hfrac
    linarith only [hAP, hpN, hrest, mul_add (Real.sqrt N) B (P * Real.exp (-a/2)),
      mul_comm (P * Real.exp (-a/2)) (Real.sqrt N)]
  simpa only [hquad, ite_true] using c.normalized_sqrt_error hc hN hx
    (add_nonneg hB (mul_nonneg hp (Real.exp_pos _).le)) hE hvolume

/-- Apply the monotone unfactored zero bound at the cell's modulus cap. -/
theorem Cell.quadratic_progression_error_of_modulus {c : Cell} (hquad : c.quadratic = true)
    (hc : c.Admissible) {N d : ℕ} (hN : 0 < N) (hx : c.Covers (Real.log N))
    (hd : 1 ≤ d) {E H : ℝ} (hcap : Real.log d ≤ H)
    (hAP : |E| ≤ Real.sqrt N * betaZero (Real.log d) +
      (3 * (Real.log N)^2 + 30 * Real.log N + 50))
    (hvolume : (c.volumeLower9 : ℝ)/10^9 ≤
      ∏ p ∈ (Finset.Icc 3 ⌊c.sieveZ⌋₊).filter Nat.Prime, (1 - 1/((p:ℝ)-1))) :
    let a := (c.lo : ℝ) / 256
    let b := (c.hi : ℝ) / 256
    |E| / c.normalization N ≤ (6 * Real.exp (-a/2) / ((c.volumeLower9:ℝ)/10^9)) *
      (betaZero H + (3*b^2 + 30*b + 50) * Real.exp (-a/2)) := by
  have hnonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hm := betaZero_monotoneOn hnonneg (hnonneg.trans hcap) hcap
  exact c.quadratic_progression_error hquad hc hN hx (betaZero_nonneg H)
    (hAP.trans (add_le_add (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)) (le_refl _))) hvolume

end SectionFour
