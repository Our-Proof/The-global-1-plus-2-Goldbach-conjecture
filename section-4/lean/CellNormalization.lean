import CellCertificate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SectionFour

noncomputable def Cell.sieveZ (c : Cell) : ℝ := Real.exp ((c.logZ256 : ℝ) / 256)
noncomputable def Cell.sieveY (c : Cell) : ℝ := Real.exp ((c.logY256 : ℝ) / 256)

/-- The product V_N(z) in Section 4, equation (4). Primes dividing N have
density zero and can be dropped from the product. -/
noncomputable def Cell.sieveVolume (c : Cell) (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 3 ⌊c.sieveZ⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N),
    (1 - 1 / ((p : ℝ) - 1))

/-- X V_N(z), using the quadratic or triangular weight from this run. -/
noncomputable def Cell.normalization (c : Cell) (N : ℕ) : ℝ :=
  ((N : ℝ) / (if c.quadratic then 6 else 2)) * c.sieveVolume N

theorem Cell.sieveVolume_pos (c : Cell) (N : ℕ) : 0 < c.sieveVolume N := by
  apply Finset.prod_pos
  intro p hp
  have hp3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  apply sub_pos.mpr
  apply (div_lt_one (by linarith)).2
  linarith

theorem Cell.normalization_pos (c : Cell) {N : ℕ} (hN : 0 < N) :
    0 < c.normalization N := by
  apply mul_pos _ (c.sieveVolume_pos N)
  apply div_pos (by exact_mod_cast hN)
  split <;> norm_num

/-- The actual exponential cutoffs satisfy the hypotheses used to classify
surviving complements in equation (3), up to the closed upper cell boundary. -/
theorem Cell.cutoffs_at (c : Cell) (hc : c.Admissible) {N : ℕ} (hN : 0 < N)
    (hi : Real.log N ≤ (c.hi : ℝ) / 256) :
    0 < c.sieveZ ∧ c.sieveZ < c.sieveY ∧ (N : ℝ) < c.sieveZ * c.sieveY ^ 3 := by
  have hzy : (c.logZ256 : ℝ) < c.logY256 := by exact_mod_cast hc.1
  have hab : (c.hi : ℝ) < c.logZ256 + 3 * (c.logY256 : ℝ) := by exact_mod_cast hc.2.1
  refine ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (by linarith), ?_⟩
  have hLog : Real.log (N : ℝ) < (c.logZ256 : ℝ)/256 + 3*((c.logY256 : ℝ)/256) := by
    linarith
  have h := Real.exp_lt_exp.mpr hLog
  rw [Real.exp_log (by exact_mod_cast hN), Real.exp_add,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul] at h
  exact h

end SectionFour
