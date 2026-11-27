import ChenSections.SharedWindowsLongKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace ChenSections.LongWindows

open Polynomial Real
noncomputable section

def polynomialKernel (p : Polynomial ℝ) (m n : ℕ) (scale x : ℝ) :=
  p.eval (scale*x) / (x^m * (log x)^n)

def eulerMinus (p : Polynomial ℝ) (m : ℕ) : Polynomial ℝ := X*p.derivative - C (m:ℝ)*p

theorem polynomialKernel_hasDerivAt (p : Polynomial ℝ) {m n : ℕ}
    (hm : m=1 ∨ m=2) (hn : n=1 ∨ n=2) (scale : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (polynomialKernel p m n scale)
      (polynomialKernel (eulerMinus p m) (m+1) n scale x -
        n*polynomialKernel p (m+1) (n+1) scale x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hl := (log_pos hx).ne'
  have hnum := (p.hasDerivAt (scale*x)).comp x ((hasDerivAt_id x).const_mul scale)
  have hden := ((hasDerivAt_id x).pow m).mul ((hasDerivAt_log hx0).pow n)
  have h := hnum.div hden (mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hl))
  convert h using 1
  · rfl
  · rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;>
      simp [polynomialKernel,eulerMinus] <;> field_simp [hx0,hl] <;> ring

def densitySlope (scale x : ℝ) :=
  polynomialKernel (eulerMinus profilePolynomial 1) 2 1 scale x - polynomialKernel profilePolynomial 2 2 scale x

def densityCurvature (scale x : ℝ) :=
  polynomialKernel (eulerMinus (eulerMinus profilePolynomial 1) 2) 3 1 scale x -
    polynomialKernel (eulerMinus profilePolynomial 1) 3 2 scale x -
    polynomialKernel (eulerMinus profilePolynomial 2) 3 2 scale x +
    2*polynomialKernel profilePolynomial 3 3 scale x

theorem density_hasDerivAt (scale : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (polynomialKernel profilePolynomial 1 1 scale) (densitySlope scale x) x := by
  simpa [densitySlope] using polynomialKernel_hasDerivAt profilePolynomial (m:=1) (n:=1)
    (Or.inl rfl) (Or.inl rfl) scale hx

theorem densitySlope_hasDerivAt (scale : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (densitySlope scale) (densityCurvature scale x) x := by
  have h := (polynomialKernel_hasDerivAt (eulerMinus profilePolynomial 1) (m:=2) (n:=1)
    (Or.inr rfl) (Or.inl rfl) scale hx).sub
    (polynomialKernel_hasDerivAt profilePolynomial (m:=2) (n:=2) (Or.inr rfl) (Or.inr rfl) scale hx)
  convert h using 1
  · rfl
  · simp only [densityCurvature,Nat.cast_one,Nat.cast_ofNat,one_mul,
      show (2:ℕ)+1=3 by decide,show (1:ℕ)+1=2 by decide]
    ring

/-- Uniform numerator bounds for both differentiated kernels on the entire
range of the switched profile. -/
theorem euler_bounds {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |(eulerMinus profilePolynomial 1).eval z| ≤ 3.2 ∧
    |(eulerMinus profilePolynomial 2).eval z| ≤ 3.4 ∧
    |(eulerMinus (eulerMinus profilePolynomial 1) 2).eval z| ≤ 2.4 := by
  have hp (k : ℕ) : 0 ≤ z^k ∧ z^k ≤ 1 := ⟨pow_nonneg hz _,pow_le_one₀ hz hz'⟩
  have h₂ := hp 2; have h₃ := hp 3; have h₄ := hp 4
  have h₅ := hp 5; have h₆ := hp 6; have h₇ := hp 7
  simp only [abs_le,and_assoc]
  simp [eulerMinus,profilePolynomial]
  repeat' apply And.intro
  all_goals nlinarith only [h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2,h₇.1,h₇.2]

end
end ChenSections.LongWindows
