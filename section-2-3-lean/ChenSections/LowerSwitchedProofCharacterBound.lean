import ChenSections.LowerSwitchedProofArithmetic
import ChenSections.LowerSwitchedProofMellinBound
import ChenSections.SharedMoments
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! Removal of the trivial primitive conductor and the absolute Mellin integral
for each of the two genuine prime windows. -/

namespace ChenSections.LowerSwitchedProofCharacterBound

open LowerSwitchedProof LowerSwitchedProofProjection LowerSwitchedProofCharacters
open LowerSwitchedProofConductors LowerSwitchedProofFactorization LowerSwitchedProofArithmetic
open LowerSwitchedProofMellin LowerSwitchedProofMellinBound PrimitiveCharacters
open MeasureTheory Complex DirichletCharacter
open scoped BigOperators Classical
noncomputable section

def conductorMass (N : ℕ) (f : Finset ℕ) : ℂ := ∑ χ ∈ primitiveFamily (modulus f),
  star (χ (N:ZMod (modulus f))) * characterMass N χ

private theorem empty_coefficient (N : ℕ) : conductorCoefficient N ∅ = (localPrincipal N:ℂ) := by
  rw [←principal_coefficient]
  unfold conductorCoefficient
  simp

private theorem empty_mass (N : ℕ) : conductorMass N ∅ = (principalMass N:ℂ) := by
  have hf : primitiveFamily 1 = {1} := by
    ext χ
    simp only [primitiveFamily,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · exact fun _ => Subsingleton.elim _ _
    · rintro rfl
      exact isPrimitive_one_level_one
  have he : characterMass N (1:DirichletCharacter ℂ 1) = (principalMass N:ℂ) := by
    simp only [characterMass,principalMass,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Subsingleton.elim (product t:ZMod 1) 1,map_one,mul_one]
  change (∑ χ ∈ primitiveFamily 1, star (χ (N:ZMod 1))*characterMass N χ) = _
  simp only [hf,Finset.sum_singleton,he]
  rw [Subsingleton.elim (N:ZMod 1) 1,map_one,star_one,one_mul]

theorem characterError_eq (N : ℕ) : characterError N =
    ∑ f ∈ ((sievePrimes N).powerset.erase ∅), conductorCoefficient N f * conductorMass N f := by
  have he := enlargedSum_eq_characters N
  change (enlargedSum N:ℂ) = ∑ f ∈ (sievePrimes N).powerset, conductorCoefficient N f * conductorMass N f at he
  rw [enlargedSum_eq N,←Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _),
    empty_coefficient,empty_mass,mul_comm (localPrincipal N:ℂ)] at he
  exact add_left_cancel he

def positiveIntegral {f : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) (a b : ℝ) : ℝ :=
  ∫ v : ℝ, ‖transform (critical v)‖ *
    ‖column (shortPrimes N a b) (fun q => χ (q:ZMod f)) (critical v)‖ *
    ‖column (longPrimes N) (fun p => (longWindow a (Real.log p):ℂ)*χ (p:ZMod f)) (critical v)‖^2

theorem norm_primeIntegral {f N : ℕ} (hN : 0 < N) (χ : DirichletCharacter ℂ f) (a b : ℝ) :
    ‖primeIntegral N χ a b‖ ≤ (1/(2*Real.pi))*Real.sqrt (N:ℝ)*positiveIntegral N χ a b := by
  have hR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hpow (v : ℝ) : ‖(N:ℂ)^(critical v)‖ = Real.sqrt (N:ℝ) := by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hR,critical_re,Real.sqrt_eq_rpow]
  let Q := fun v => column (shortPrimes N a b) (fun q => χ (q:ZMod f)) (critical v)
  let P := fun v => column (longPrimes N) (fun p => (longWindow a (Real.log p):ℂ)*χ (p:ZMod f)) (critical v)
  let F := fun v => transform (critical v)*((N:ℂ)^(critical v)*Q v*(P v)^2)
  have he (v : ℝ) : ‖F v‖ = Real.sqrt (N:ℝ)*(‖transform (critical v)‖*‖Q v‖*‖P v‖^2) := by
    simp only [F,norm_mul,norm_pow,hpow]
    ring
  change ‖(1/(2*Real.pi):ℝ) • (∫ v : ℝ, F v)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm F) (by positivity)).trans_eq ?_
  simp_rw [he]
  rw [integral_const_mul]
  change _ = _ * (∫ v : ℝ, ‖transform (critical v)‖*‖Q v‖*‖P v‖^2)
  ring

theorem critical_kernel (v : ℝ) : ‖transform (critical v)‖ ≤ SharedMoments.mellinAbs v := by
  simpa [SharedMoments.mellinAbs,kernel,critical] using transform_le_unshifted v

/-- The arithmetic error is controlled only by the two primitive window
families at nonempty retained conductors. -/
theorem error_le_two_windows {N : ℕ} (hN : 0 < N) :
    ‖characterError N‖ ≤ (Real.log N/4) *
      ∑ f ∈ ((sievePrimes N).powerset.erase ∅), ‖conductorCoefficient N f‖ *
        ((∑ χ ∈ primitiveFamily (modulus f), ‖primeIntegral N χ (65/16) 9‖) +
         (∑ χ ∈ primitiveFamily (modulus f), ‖primeIntegral N χ 9 12.625‖)) := by
  have hlog : 0 ≤ Real.log N/4 := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by norm_num)
  rw [characterError_eq,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro f hf
  have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp hf).2
  have hpos : 0 < modulus f := Finset.prod_pos fun p hp => (small_prime (hsub hp)).1.pos
  let : NeZero (modulus f) := ⟨hpos.ne'⟩
  rw [norm_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold conductorMass
  apply (norm_sum_le _ _).trans
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro χ hχ
  rw [norm_mul,norm_star,characterMass_eq _ hN,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
  have h₁ := mul_le_of_le_one_left
    (mul_nonneg hlog (norm_nonneg (primeIntegral N χ (65/16) 9 + primeIntegral N χ 9 12.625)))
    (χ.norm_le_one (N:ZMod (modulus f)))
  exact h₁.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hlog)

end
end ChenSections.LowerSwitchedProofCharacterBound
