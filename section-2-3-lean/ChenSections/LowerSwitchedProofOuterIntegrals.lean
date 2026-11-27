import ChenSections.LowerSwitchedProofOuter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact evaluation of the positive cell measure in the switched quadrature. -/

namespace ChenSections.LowerSwitchedProofOuterIntegrals

open MeasureTheory LowerSwitch LowerSwitchedProofOuter
open scoped Interval
noncomputable section

def antiderivative (v : ℝ) : ℝ :=
  (-1/2) * Real.exp (-2*v) + (44/129) * Real.exp (-3*v) - (1/344) * Real.exp (-4*v) -
    (1/1290) * Real.exp (-5*v) - (1/3096) * Real.exp (-6*v) - (1/1204) * Real.exp (-7*v)

private theorem derivative (v : ℝ) : HasDerivAt antiderivative (kernelDensity v) v := by
  have h (k : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-k*t)) (-k*Real.exp (-k*v)) v := by
    convert ((hasDerivAt_id v).const_mul (-k)).exp using 1 <;> simp [id_eq,mul_comm]
  have hh := ((((((h 2).const_mul (-1/2)).add ((h 3).const_mul (44/129))).sub
    ((h 4).const_mul (1/344))).sub ((h 5).const_mul (1/1290))).sub
    ((h 6).const_mul (1/3096))).sub ((h 7).const_mul (1/1204))
  convert hh using 1
  · funext x
    norm_num [antiderivative]
  unfold kernelDensity
  rw [principalKernel_coefficients]
  have he (n : ℕ) : Real.exp (-v)^n = Real.exp (-(n:ℝ)*v) := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  rw [he 2,he 3,he 4,he 5,he 6,he 7]
  push_cast
  ring

theorem cell_exact (j : ℕ) : cellMass j = antiderivative (cellEndpoint (j+1)) -
    antiderivative (cellEndpoint j) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => derivative v)
  have h : Continuous kernelDensity := by unfold kernelDensity switchedWeight logTruncation; fun_prop
  exact h.intervalIntegrable _ _

def powerCombination (P : ℕ → ℝ) (j : ℕ) := (-1/2)*P (2*j) + (44/129)*P (3*j) -
      (1/344)*P (4*j) - (1/1290)*P (5*j) - (1/3096)*P (6*j) - (1/1204)*P (7*j)

theorem antiderivative_grid (j : ℕ) :
    antiderivative (cellEndpoint j) = powerCombination (fun n => Real.exp (-1/32:ℝ)^n) j := by
  have he (k : ℕ) : Real.exp (-(k:ℝ)*cellEndpoint j) = Real.exp (-1/32:ℝ)^(k*j) := by
    rw [←Real.exp_nat_mul]
    congr 1
    dsimp [cellEndpoint]
    push_cast
    ring
  unfold antiderivative powerCombination
  simp only [neg_div] at he ⊢
  rw [←he 2,←he 3,←he 4,←he 5,←he 6,←he 7]
  norm_num

theorem cell_exact_powers (j : ℕ) :
    cellMass j = powerCombination (fun n => Real.exp (-1/32:ℝ)^n) (j+1) -
      powerCombination (fun n => Real.exp (-1/32:ℝ)^n) j := by
  rw [cell_exact,antiderivative_grid,antiderivative_grid]

theorem exponential_base :
    (969233234475:ℝ)/1000000000000 ≤ Real.exp (-1/32) ∧
      Real.exp (-1/32) ≤ (969233234477:ℝ)/1000000000000 := by
  have hl := Real.sum_le_exp_of_nonneg (show 0 ≤ (1/32:ℝ) by norm_num) 10
  have hu := Real.exp_bound' (x:=(1/32:ℝ)) (by norm_num) (by norm_num) (n:=10) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hl hu
  rw [show (-1/32:ℝ) = -(1/32) by ring, Real.exp_neg,←one_div]
  constructor
  · apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith only [hu]
  · apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hl]

end
end ChenSections.LowerSwitchedProofOuterIntegrals
