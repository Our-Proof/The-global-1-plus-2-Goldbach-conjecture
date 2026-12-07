import Section4.Concrete
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 4: actual integrals of the two polynomial weights

This module identifies the existing `normalizingMass` with
`(N * integral of the selected weight over 0..1) * eulerProduct N z`.
It does not change Concrete, assert an analytic estimate, or verify a
numerical integration implementation.
-/

namespace Section4

set_option autoImplicit false

/-- The two source weights, with the same Boolean convention as `primeWeight`. -/
def polynomialWeight (quadratic : Bool) (x : ℝ) : ℝ :=
  if quadratic then x * (1 - x) else 1 - x

/-- Both weights are continuous on the whole real line. -/
theorem polynomialWeight_continuous (quadratic : Bool) :
    Continuous (polynomialWeight quadratic) := by
  cases quadratic
  · exact continuous_const.sub continuous_id
  · exact continuous_id.mul (continuous_const.sub continuous_id)

/-- In particular, the interval integrals below are genuine integrable weights. -/
theorem polynomialWeight_intervalIntegrable (quadratic : Bool) (a b : ℝ) :
    IntervalIntegrable (polynomialWeight quadratic) MeasureTheory.volume a b :=
  (polynomialWeight_continuous quadratic).intervalIntegrable a b

/-- The triangular weight has integral one half, using the actual interval integral. -/
theorem linearWeight_intervalIntegral :
    (∫ x : ℝ in (0 : ℝ)..1, (1 - x)) = (1 : ℝ) / 2 := by
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hx : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hc hx]
  norm_num [integral_id]

/-- The quadratic weight has integral one sixth, not a numerical approximation. -/
theorem quadraticWeight_intervalIntegral :
    (∫ x : ℝ in (0 : ℝ)..1, x * (1 - x)) = (1 : ℝ) / 6 := by
  have hpoly : (fun x : ℝ => x * (1 - x)) = (fun x : ℝ => x - x ^ 2) := by
    funext x
    ring
  have hx : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hx2 : IntervalIntegrable (fun x : ℝ => x ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable 0 1
  rw [hpoly, intervalIntegral.integral_sub hx hx2]
  norm_num [integral_id, integral_pow]

/-- A single formula follows the same selector as the existing finite prime sum. -/
theorem polynomialWeight_intervalIntegral (quadratic : Bool) :
    (∫ x : ℝ in (0 : ℝ)..1, polynomialWeight quadratic x) =
      if quadratic then (1 : ℝ) / 6 else (1 : ℝ) / 2 := by
  cases quadratic
  · exact linearWeight_intervalIntegral
  · exact quadraticWeight_intervalIntegral

/-- The integrated continuous weight is exactly the weight used at each prime. -/
theorem primeWeight_eq_log_mul_polynomialWeight (quadratic : Bool) (N p : ℕ) :
    primeWeight quadratic N p =
      Real.log (p : ℝ) * polynomialWeight quadratic ((p : ℝ) / (N : ℝ)) := by
  cases quadratic <;> simp [primeWeight, polynomialWeight, mul_assoc]

/-- The existing Concrete mass is exactly the source's `(N * integral w) * V_N(z)`.
No positivity, primality, parity, or cutoff hypothesis is needed for this identity. -/
theorem normalizingMass_eq_weightIntegral (quadratic : Bool) (N : ℕ) (z : ℝ) :
    normalizingMass quadratic N z =
      ((N : ℝ) * ∫ x : ℝ in (0 : ℝ)..1, polynomialWeight quadratic x) *
        eulerProduct N z := by
  cases quadratic <;>
    simp [normalizingMass, polynomialWeight_intervalIntegral, div_eq_mul_inv]

/-- Literal triangular-weight specialization of the mass identity. -/
theorem triangular_normalizingMass_eq_intervalIntegral (N : ℕ) (z : ℝ) :
    normalizingMass false N z =
      ((N : ℝ) * ∫ x : ℝ in (0 : ℝ)..1, (1 - x)) * eulerProduct N z := by
  simpa only [polynomialWeight, Bool.false_eq_true, if_false] using
    normalizingMass_eq_weightIntegral false N z

/-- Literal quadratic-weight specialization of the mass identity. -/
theorem quadratic_normalizingMass_eq_intervalIntegral (N : ℕ) (z : ℝ) :
    normalizingMass true N z =
      ((N : ℝ) * ∫ x : ℝ in (0 : ℝ)..1, x * (1 - x)) * eulerProduct N z := by
  simpa only [polynomialWeight, if_true] using
    normalizingMass_eq_weightIntegral true N z

end Section4
