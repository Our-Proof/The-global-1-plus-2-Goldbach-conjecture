import ChenSections.LowerSwitchedProofMajorantShift
import ChenSections.LowerSwitchedProofSpectrum

/-! The numerical zero costs for the two Fourier windows of the first cell. -/

namespace ChenSections.LowerSwitchedProofZeroBudget
open LowerSwitchedProofLongNumerics LowerSwitchedProofMajorant LowerSwitchedProofMajorantIntegral
open LowerSwitchedProofPoissonConvolution LowerSwitchedProofMajorantShift LowerSwitchedProofFourierTest
open DirichletWindowFormula Zeta23 Zeta23.ThmE MeasureTheory Real
noncomputable section

private theorem budget [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 1<q) (hprim : χ.IsPrimitive)
    {l T : ℝ} (h : Valid l T) (τ H I J : ℝ) (hH : massCap l ≤ H) (hI : fullIntegral l T ≤ I)
    (hJ : fullLogIntegral l T ≤ J) (hH0 : 0 ≤ H) :
    ‖literatureRHSchi (parity χ) q (coeff χ) (test l τ)‖ ≤
      ((log q+log (4+|τ|)+0.2)*(4*H+2*I)+4*H*0.406+2*J)/4 := by
  obtain ⟨hg,hglog,hi,hj⟩ := whole_line h
  have hs := LowerSwitchedProofSpectrum.zero_bound χ hq hprim h.plateau.le h.pos τ hg hglog
  have hq0 : 1 ≤ (q:ℝ) := by exact_mod_cast hq.le
  have htot : 0 ≤ log q + log (4+|τ|) + 0.2 := by
    linarith [log_nonneg hq0,log_nonneg (by linarith [abs_nonneg τ] : 1 ≤ 4+|τ|)]
  have hu := mul_le_mul_of_nonneg_left (hi.trans (by linarith only [hH,hI] : 4*massCap l+2*fullIntegral l T ≤ 4*H+2*I)) htot
  have hlog0 : 0 ≤ log ((3:ℝ)/2) := log_nonneg (by norm_num)
  have hl := mul_le_mul hH log_three_halves hlog0 hH0
  linarith only [hs,hu,hj,hJ,hl]

theorem zero_budgets [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 1<q)
    (hprim : χ.IsPrimitive) (τ : ℝ) :
    ‖literatureRHSchi (parity χ) q (coeff χ) (test (65/16) τ)‖ ≤ 1.1+0.8*(log q+log (4+|τ|)) ∧
    ‖literatureRHSchi (parity χ) q (coeff χ) (test 9 τ)‖ ≤ 0.825+0.55*(log q+log (4+|τ|)) := by
  have h₁ : Valid (65/16) 0.277 := by
    constructor <;> norm_num [risingMass,risingDecay,fallingMass,fallingDecay,plateauMass,plateauDecay,plateauEnd]
  have h₂ : Valid 9 0.529 := by
    constructor <;> norm_num [risingMass,risingDecay,fallingMass,fallingDecay,plateauMass,plateauDecay,plateauEnd]
  have hq0 : 1 ≤ (q:ℝ) := by exact_mod_cast hq.le
  have h0 := add_nonneg (log_nonneg hq0) (log_nonneg (by linarith [abs_nonneg τ] : 1 ≤ 4+|τ|))
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ := integrated_windows
  exact ⟨(budget χ hq hprim h₁ τ _ _ _ a b c (by norm_num)).trans (by linarith only [h0]),
    (budget χ hq hprim h₂ τ _ _ _ d e f (by norm_num)).trans (by linarith only [h0])⟩

end
end ChenSections.LowerSwitchedProofZeroBudget
