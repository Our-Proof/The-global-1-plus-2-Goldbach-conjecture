import ChenSections.SharedWindowsLongKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ChenSections.LongWindows

open Real Set MeasureTheory
noncomputable section

def logMonomial (a : ℝ) (n : ℕ) (x : ℝ) := x^a / (log x)^n

private theorem logMonomial_deriv (a : ℝ) {n : ℕ} (hn : n=1 ∨ n=2) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (logMonomial a n)
      (a*logMonomial (a-1) n x - n*logMonomial (a-1) (n+1) x) x := by
  have hx0 : 0 < x := by linarith
  have hl := (log_pos hx).ne'
  have hp := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx0.ne')
  have h := hp.div ((Real.hasDerivAt_log hx0.ne').pow n) (pow_ne_zero _ hl)
  convert h using 1
  · rfl
  · rcases hn with rfl | rfl <;> simp [logMonomial, Real.rpow_sub hx0] <;> field_simp [hx0.ne',hl] <;> ring

def monomialSlope (a : ℝ) (x : ℝ) :=
  a*logMonomial (a-1) 1 x - logMonomial (a-1) 2 x

def monomialCurvature (a : ℝ) (x : ℝ) :=
  a*(a-1)*logMonomial (a-2) 1 x + (1-2*a)*logMonomial (a-2) 2 x +
    2*logMonomial (a-2) 3 x

theorem monomial_hasDerivAt (a : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (logMonomial a 1) (monomialSlope a x) x := by
  simpa only [monomialSlope,Nat.cast_one,one_mul] using logMonomial_deriv a (n:=1) (Or.inl rfl) hx

theorem monomialSlope_hasDerivAt (a : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (monomialSlope a) (monomialCurvature a x) x := by
  have h := ((logMonomial_deriv (a-1) (n:=1) (Or.inl rfl) hx).const_mul a).sub
    (logMonomial_deriv (a-1) (n:=2) (Or.inr rfl) hx)
  convert h using 1
  · rfl
  · simp only [monomialCurvature,show a-1-1=a-2 by ring,Nat.cast_one,Nat.cast_ofNat,
      show (1:ℕ)+1=2 by decide,show (2:ℕ)+1=3 by decide]
    ring

theorem monomialCurvature_bound {a T x : ℝ} (ha : 1 ≤ a) (hT : 0 < T)
    (hx : 0 < x) (hTx : T ≤ log x) :
    |monomialCurvature a x| ≤
      x^(a-2)/T * (a*(a-1)+(2*a-1)/T+2/T^2) := by
  have hl := hT.trans_le hTx
  have hw := one_div_le_one_div_of_le hT hTx
  have hw0 : 0 ≤ 1/log x := by positivity
  have hw2 := (sq_le_sq₀ hw0 (one_div_pos.mpr hT).le).mpr hw
  have ha₀ : 0 ≤ a*(a-1) := mul_nonneg (by linarith) (by linarith)
  have hc₀ : 0 ≤ 2*a-1 := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hw hc₀
  have h₂ := mul_nonneg hc₀ hw0
  have hb : |a*(a-1) - (2*a-1)*(1/log x) + 2*(1/log x)^2| ≤
      a*(a-1)+(2*a-1)/T+2/T^2 := by
    rw [show (2*a-1)/T = (2*a-1)*(1/T) by ring, show 2/T^2 = 2*(1/T)^2 by ring]
    rw [abs_le]
    constructor <;> nlinarith only [ha₀,h₁,h₂,hw2,sq_nonneg (1/log x),sq_nonneg (1/T)]
  have he : monomialCurvature a x = (x^(a-2)/log x)*
      (a*(a-1) - (2*a-1)*(1/log x) + 2*(1/log x)^2) := by
    unfold monomialCurvature logMonomial
    field_simp [hl.ne']
    ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg (rpow_nonneg hx.le _) hl.le)]
  apply mul_le_mul _ hb (abs_nonneg _) (div_nonneg (rpow_nonneg hx.le _) hT.le)
  exact div_le_div_of_nonneg_left (rpow_nonneg hx.le _) hT hTx

/-- Exact antiderivative for the power-law envelope after inserting the
integrated prime-counting error. -/
theorem exponential_power_integral (k T V : ℝ) (hk : 2 ≤ k) (hTV : T ≤ V) :
    exp (-k*V) * (∫ x in exp T..exp V, x^(k-3/2)) ≤ exp (-T/2)/(k-1/2) := by
  have hu := exp_pos T
  have hv := exp_pos V
  have hpow := integral_rpow (a:=exp T) (b:=exp V) (r:=k-3/2) (Or.inl (by linarith))
  rw [hpow,show k-3/2+1=k-1/2 by ring]
  have hd : 0 < k-1/2 := by linarith
  have hpos : 0 ≤ (exp T)^(k-1/2) := Real.rpow_nonneg hu.le _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  calc
    _ ≤ exp (-k*V)*(exp V)^(k-1/2) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hpos) (exp_pos _).le
    _ = exp (-V/2) := by
      rw [rpow_def_of_pos hv,log_exp,←exp_add]
      congr 1; ring
    _ ≤ _ := exp_le_exp.mpr (by linarith)

end
end ChenSections.LongWindows
