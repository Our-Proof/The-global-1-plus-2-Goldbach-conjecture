import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 4: real budgets, positive normalization, and endpoint uniformity

This module proves order-theoretic implications over actual real quantities.
The analytic estimates for the ordinary, principal, character, and endpoint
terms remain explicit hypotheses. In particular, this is not a proof of
Proposition 4.1, of any explicit formula, or of a numerical verifier.

All four terms of a budget must use the same units. A normalized application
must additionally supply a positive scale and a lower bound for the desired
weighted count. The intended scale in the paper is `X * V_N(z)`.
-/

namespace Section4

set_option autoImplicit false

/-- A lower ordinary bound and three upper loss bounds give a lower budget. -/
theorem budget_le_remainder
    {ordinary principal character endpoint B M R E : ℝ}
    (hordinary : B ≤ ordinary)
    (hprincipal : principal ≤ M)
    (hcharacter : character ≤ R)
    (hendpoint : endpoint ≤ E) :
    B - M - R - E ≤ ordinary - principal - character - endpoint := by
  linarith

/-- A strictly positive budget forces a strictly positive actual remainder. -/
theorem remainder_pos_of_budget
    {ordinary principal character endpoint B M R E : ℝ}
    (hordinary : B ≤ ordinary)
    (hprincipal : principal ≤ M)
    (hcharacter : character ≤ R)
    (hendpoint : endpoint ≤ E)
    (hbudget : 0 < B - M - R - E) :
    0 < ordinary - principal - character - endpoint := by
  exact lt_of_lt_of_le hbudget
    (budget_le_remainder hordinary hprincipal hcharacter hendpoint)

/-- The link from the remainder to the desired weight is a separate hypothesis. -/
theorem desired_pos_of_budget
    {ordinary principal character endpoint desired B M R E : ℝ}
    (hordinary : B ≤ ordinary)
    (hprincipal : principal ≤ M)
    (hcharacter : character ≤ R)
    (hendpoint : endpoint ≤ E)
    (hbudget : 0 < B - M - R - E)
    (hdesired : ordinary - principal - character - endpoint ≤ desired) :
    0 < desired := by
  exact lt_of_lt_of_le
    (remainder_pos_of_budget hordinary hprincipal hcharacter hendpoint hbudget)
    hdesired

/-- Multiplication by a positive normalization scale preserves positivity. -/
theorem scaled_pos
    {scale value : ℝ} (hscale : 0 < scale) (hvalue : 0 < value) :
    0 < scale * value := by
  exact mul_pos hscale hvalue

/-- Division by a positive normalization scale preserves positivity. -/
theorem normalized_pos
    {scale value : ℝ} (hscale : 0 < scale) (hvalue : 0 < value) :
    0 < value / scale := by
  exact div_pos hvalue hscale

/-- Recover unnormalized positivity; no inference is made for nonpositive scales. -/
theorem pos_of_normalized_pos
    {scale value : ℝ} (hscale : 0 < scale) (hvalue : 0 < value / scale) :
    0 < value := by
  have h := (div_pos_iff.mp hvalue)
  rcases h with h | h
  · exact h.1
  · linarith [h.2]

/-- Positive normalization neither creates nor destroys strict positivity. -/
theorem normalized_pos_iff
    {scale value : ℝ} (hscale : 0 < scale) :
    0 < value / scale ↔ 0 < value := by
  exact ⟨pos_of_normalized_pos hscale, normalized_pos hscale⟩

/-- The intended normalization needs independent positivity of both factors. -/
theorem normalization_scale_pos
    {X V : ℝ} (hX : 0 < X) (hV : 0 < V) : 0 < X * V := by
  exact mul_pos hX hV

/-- Positivity for the paper's triangular normalization, conditional on `V > 0`. -/
theorem triangular_normalization_pos
    {N V : ℝ} (hN : 0 < N) (hV : 0 < V) : 0 < (N / 2) * V := by
  exact mul_pos (div_pos hN (by linarith)) hV

/-- Positivity for the paper's quadratic normalization, conditional on `V > 0`. -/
theorem quadratic_normalization_pos
    {N V : ℝ} (hN : 0 < N) (hV : 0 < V) : 0 < (N / 6) * V := by
  exact mul_pos (div_pos hN (by linarith)) hV

/-- Use componentwise bounds in normalized units to recover positive raw weight.

`ordinary`, `principal`, `character`, `endpoint`, and `desired` are raw weights;
`B`, `M`, `R`, and `E` bound their quotients by the *same* positive `scale`.
The inequality for the desired quotient is not a sieve theorem proved here.
-/
theorem desired_pos_of_normalized_budget
    {scale ordinary principal character endpoint desired B M R E : ℝ}
    (hscale : 0 < scale)
    (hordinary : B ≤ ordinary / scale)
    (hprincipal : principal / scale ≤ M)
    (hcharacter : character / scale ≤ R)
    (hendpoint : endpoint / scale ≤ E)
    (hbudget : 0 < B - M - R - E)
    (hdesired : ordinary / scale - principal / scale - character / scale -
      endpoint / scale ≤ desired / scale) :
    0 < desired := by
  apply pos_of_normalized_pos hscale
  exact desired_pos_of_budget hordinary hprincipal hcharacter hendpoint hbudget hdesired

/-- Equivalent interface when the desired-weight comparison is supplied in raw units. -/
theorem desired_pos_of_normalized_budget_of_raw_comparison
    {scale ordinary principal character endpoint desired B M R E : ℝ}
    (hscale : 0 < scale)
    (hordinary : B ≤ ordinary / scale)
    (hprincipal : principal / scale ≤ M)
    (hcharacter : character / scale ≤ R)
    (hendpoint : endpoint / scale ≤ E)
    (hbudget : 0 < B - M - R - E)
    (hdesired : ordinary - principal - character - endpoint ≤ desired) :
    0 < desired := by
  apply desired_pos_of_normalized_budget hscale hordinary hprincipal hcharacter
    hendpoint hbudget
  simpa only [sub_div] using (div_le_div_of_nonneg_right hdesired (le_of_lt hscale))

/-- Section 4 left-endpoint uniformity of the exponential error factor. -/
theorem exp_neg_half_le_of_le
    {a L : ℝ} (haL : a ≤ L) :
    Real.exp (-L / 2) ≤ Real.exp (-a / 2) := by
  apply Real.exp_le_exp.mpr
  linarith

/-- The same error-factor comparison after writing `L = log N`. -/
theorem exp_neg_log_half_le
    {a N : ℝ} (haN : a ≤ Real.log N) :
    Real.exp (-Real.log N / 2) ≤ Real.exp (-a / 2) := by
  exact exp_neg_half_le_of_le haN

/-- A nonnegative prefactor preserves the uniform exponential comparison. -/
theorem scaled_exp_neg_half_le
    {a L C : ℝ} (haL : a ≤ L) (hC : 0 ≤ C) :
    C * Real.exp (-L / 2) ≤ C * Real.exp (-a / 2) := by
  exact mul_le_mul_of_nonneg_left (exp_neg_half_le_of_le haL) hC

/-- Transfer a supported-modulus log bound from the left endpoint to any `L ≥ a`. -/
theorem log_modulus_le_three_fifths
    {a L d : ℝ} (hd : Real.log d ≤ 3 * a / 5) (haL : a ≤ L) :
    Real.log d ≤ 3 * L / 5 := by
  linarith

/-- Exactly the logarithmic uniformity implication used in Section 4.

This is an order implication. Applying progression estimates also needs the
paper's separate domain, parity, coprimality, and support hypotheses.
-/
theorem log_modulus_le_of_left_endpoint
    {a d N : ℝ} (hd : Real.log d ≤ 3 * a / 5) (haN : a ≤ Real.log N) :
    Real.log d ≤ 3 * Real.log N / 5 := by
  exact log_modulus_le_three_fifths hd haN

/-- Exponentiating the log bound requires positive `d` to recover `d` itself. -/
theorem modulus_le_exp_of_left_endpoint
    {a d N : ℝ} (hdpos : 0 < d)
    (hd : Real.log d ≤ 3 * a / 5) (haN : a ≤ Real.log N) :
    d ≤ Real.exp (3 * Real.log N / 5) := by
  calc
    d = Real.exp (Real.log d) := (Real.exp_log hdpos).symm
    _ ≤ Real.exp (3 * Real.log N / 5) :=
      Real.exp_le_exp.mpr (log_modulus_le_of_left_endpoint hd haN)

/-- Positivity of the triangular weight; the lower endpoint is not needed. -/
theorem linear_weight_pos
    {x : ℝ} (hx : x < 1) : 0 < 1 - x := by
  linarith

/-- Positivity of the quadratic weight on the open unit interval. -/
theorem quadratic_weight_pos
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < x * (1 - x) := by
  exact mul_pos hx0 (linear_weight_pos hx1)

/-- The two weights used in the paper are both positive for `0 < x < 1`. -/
theorem weights_pos_on_unit_interval
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < 1 - x ∧ 0 < x * (1 - x) := by
  exact ⟨linear_weight_pos hx1, quadratic_weight_pos hx0 hx1⟩

end Section4
