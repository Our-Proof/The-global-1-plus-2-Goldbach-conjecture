import ChenSections.GRHHypotheses
import ChenSections.SharedWindowsPowerBound
import ChenSections.LowerSwitchedProofZeroBudget
import ChenSections.LowerSwitchedProofPrincipalBudget

namespace ChenSections.LowerSwitchedProofComplete
open LowerSwitchedProofProjection LowerSwitchedProofCharacters LowerSwitchedProofShort
  LowerSwitchedProofLong LowerSwitchedProofZeroBudget PrimitiveCharacters LongWindowsPower
noncomputable section

theorem long_columns [GeneralizedRiemannHypothesis] {N : ℕ} (hlo : 325/8≤Real.log N) :
    FirstLongColumnEstimate N ∧ SecondLongColumnEstimate N := by
  classical
  have hN : 0<N := by
    by_contra! h
    have hh : N=0 := by omega
    subst N; norm_num at hlo
  have both (f : Finset ℕ) (hf : f ∈ ((sievePrimes N).powerset.erase ∅))
      (χ : DirichletCharacter ℂ (modulus f)) (hχ : χ∈primitiveFamily (modulus f)) (τ : ℝ) :
      ‖longColumn N χ (65/16) τ‖ ≤ 1.60+0.80*(Real.log (modulus f:ℝ)+Real.log (4+|τ|)) ∧
      ‖longColumn N χ 9 τ‖ ≤ 1.21+0.55*(Real.log (modulus f:ℝ)+Real.log (4+|τ|)) := by
    have hq := modulus_above_one hf
    let : NeZero (modulus f) := ⟨by omega⟩
    obtain ⟨h₁,h₂⟩ := restored_windows χ τ hN hlo
    obtain ⟨z₁,z₂⟩ := zero_budgets χ hq (Finset.mem_filter.mp hχ).2 τ
    exact ⟨by linarith only [h₁,z₁],by linarith only [h₂,z₂]⟩
  exact ⟨fun f hf χ hχ τ => (both f hf χ hχ τ).1,fun f hf χ hχ τ => (both f hf χ hχ τ).2⟩

theorem sharp_charge [GeneralizedRiemannHypothesis] {N : ℕ} (hN : 0<N)
    (hlo : 42.83≤Real.log N) (hhi : Real.log N≤43) (hpsi : UpperSupportProof.IntegratedPsiBound) :
    LowerArithmetic.sharpSwitchedHalfCharge N ≤
      (0.169081*1.028068+0.00836+3.1/10^31)*(((N:ℝ)/6)*Manuscript.lowerProduct N) := by
  obtain ⟨h₁,h₂⟩ := long_columns (N:=N) (by linarith only [hlo])
  exact LowerSwitchedProofPrincipalBudget.sharp_charge_from_windows hN hlo hhi hpsi h₁ h₂

end
end ChenSections.LowerSwitchedProofComplete
