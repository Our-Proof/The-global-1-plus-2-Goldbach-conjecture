import ChenSections.LowerSwitchedProofPoissonConvolution
import ChenSections.LowerSwitchedProofMajorant
import ChenSections.LowerSwitchedProofFourierTest
import ChenSections.DirichletPoissonZeroMass
import ChenSections.DirichletWindowFormula

namespace ChenSections.LowerSwitchedProofSpectrum
noncomputable section
open Complex MeasureTheory Zeta23 Zeta23.ThmE DirichletWindowFormula
open LowerSwitchedProofPoissonWindow LowerSwitchedProofPoissonConvolution LowerSwitchedProofMajorant
open LowerSwitchedProofFourierTest LowerSwitchedProofLongNumerics

theorem finite_density [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hprim : χ.IsPrimitive)
    (s : Finset (LZeros (LSeam_of hq hprim)).carrier) (t : ℝ) :
    (∑ ρ ∈ s, ((LZeros (LSeam_of hq hprim)).mult ρ:ℝ) *
      LowerSwitchedProofPoissonWindow.poisson (t-ρ.val.im)) ≤
      (Real.log q+Real.log (4+|t|)+0.2)/2 := by
  obtain ⟨hs,hb⟩ := DirichletPoissonZeroMass.long_poisson χ hq hprim t
  apply le_trans _ hb
  have he (v : ℝ) : LowerSwitchedProofPoissonWindow.poisson (t-v) =
      (5/4:ℝ)/((5/4)^2+(v-t)^2) := by unfold LowerSwitchedProofPoissonWindow.poisson; rw [show (t-v)^2=(v-t)^2 by ring]
  simp_rw [he]
  exact hs.sum_le_tsum s (fun ρ _ => by positivity)

theorem absolute_zero_sum [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hprim : χ.IsPrimitive) {l T : ℝ} (hB : 243/16 ≤ plateauEnd l) (hT : 0<T) (τ : ℝ)
    (hg : Integrable (shifted (envelope l T)))
    (hlog : Integrable (fun v : ℝ => shifted (envelope l T) v * Real.log (1+|v|/4))) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => ‖(Z.mult ρ : ℂ) * paperFT (test l τ) (gammaOf ρ)‖) ∧
    (∑' ρ : Z.carrier, ‖(Z.mult ρ : ℂ) * paperFT (test l τ) (gammaOf ρ)‖) ≤
      ((Real.log q+Real.log (4+|τ|)+0.2)*(∫ v : ℝ, shifted (envelope l T) v) +
        (∫ v : ℝ, shifted (envelope l T) v * Real.log (1+|v|/4)))/4 := by
  let Z := LZeros (LSeam_of hq hprim)
  have hform := continuous_formula χ hq hprim (test l τ) (test_continuous l τ)
    (test_compact l τ) (modulated_decay hB τ)
  refine ⟨hform.1.norm, hform.1.norm.tsum_le_of_sum_le ?_⟩
  intro s
  have h := finite_spectrum s (fun ρ : Z.carrier => Z.mult ρ) (fun ρ : Z.carrier => ρ.val.im)
    (LowerSwitchedProofMajorant.antitone hB hT) (envelope_nonnegative hB hT) hg τ (Real.log q)
    (finite_density χ hq hprim s) hlog
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro ρ _
  rw [actual_gamma hprim ρ.prop,paperFT_shift,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (dominates hB hT _) (Nat.cast_nonneg _)

theorem zero_bound [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hprim : χ.IsPrimitive) {l T : ℝ} (hB : 243/16 ≤ plateauEnd l) (hT : 0<T) (τ : ℝ)
    (hg : Integrable (shifted (envelope l T)))
    (hlog : Integrable (fun v : ℝ => shifted (envelope l T) v * Real.log (1+|v|/4))) :
    ‖literatureRHSchi (parity χ) q (coeff χ) (test l τ)‖ ≤
      ((Real.log q+Real.log (4+|τ|)+0.2)*(∫ v : ℝ, shifted (envelope l T) v) +
        (∫ v : ℝ, shifted (envelope l T) v * Real.log (1+|v|/4)))/4 := by
  have hform := continuous_formula χ hq hprim (test l τ) (test_continuous l τ)
    (test_compact l τ) (modulated_decay hB τ)
  obtain ⟨hs,hb⟩ := absolute_zero_sum χ hq hprim hB hT τ hg hlog
  rw [← hform.2]
  exact (norm_tsum_le_tsum_norm hs).trans hb

end
end ChenSections.LowerSwitchedProofSpectrum
