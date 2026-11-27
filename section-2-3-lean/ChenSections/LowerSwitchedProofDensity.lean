import ChenSections.LowerSwitchedProofDeletion
import ChenSections.SharedWindowsAverage

namespace ChenSections.LowerSwitchedProofDensity

open LowerSwitchedProofCharacters LowerSwitchedProofProjection LowerSwitchedProofDeletion SharedWindows
open scoped BigOperators
noncomputable section

private theorem local_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ localSurvival p ∧ 0 ≤ localSpacing p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  constructor
  · exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  · unfold localSpacing
    exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))

private theorem sqrt_factors (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p) :
    Real.sqrt (∏ p ∈ s, localSpacing p) = ∏ p ∈ s, Real.sqrt (localSpacing p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp,Finset.prod_insert hp,Real.sqrt_mul (local_nonneg (hs p (Finset.mem_insert_self _ _))).2,
      ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))]

theorem modulus_totient_real (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ((modulus s).totient:ℝ) = ∏ p ∈ s, ((p:ℝ)-1) := by
  apply Complex.ofReal_injective
  push_cast
  exact totient_modulus s hs

theorem modulus_log (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Real.log (modulus s:ℝ) = ∑ p ∈ s, Real.log (p:ℝ) := by
  unfold modulus
  push_cast
  exact Real.log_prod (fun p hp => by exact_mod_cast (hs p hp).ne_zero)

theorem density_product (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) :
    density (modulus s) = ∏ p ∈ s, localSurvival p := by
  rw [density,show (modulus s).primeFactors = s by exact Nat.primeFactors_prod (fun p hp => (hs p hp).1)]
  apply Finset.prod_congr rfl
  intro p hp
  have h : (3:ℝ) ≤ p := by exact_mod_cast (hs p hp).2
  have hne : (p:ℝ)-1 ≠ 0 := by linarith
  unfold localSurvival
  field_simp
  ring

theorem correction_product (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) :
    correction (modulus s) = ∏ p ∈ s, (localSurvival p*localSpacing p) := by
  rw [correction,show (modulus s).primeFactors = s by exact Nat.primeFactors_prod (fun p hp => (hs p hp).1),
    modulus_totient_real s (fun p hp => (hs p hp).1),←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h : (3:ℝ) ≤ p := by exact_mod_cast (hs p hp).2
  have hp₀ : (p:ℝ) ≠ 0 := by linarith
  have hp₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have hp₂ : (p:ℝ)-2 ≠ 0 := by linarith
  unfold localSurvival localSpacing
  field_simp
  ring

theorem root_product (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) :
    Real.sqrt (density (modulus s) * correction (modulus s)) =
      (∏ p ∈ s, localSurvival p) * ∏ p ∈ s, Real.sqrt (localSpacing p) := by
  have hn : 0 ≤ ∏ p ∈ s, localSurvival p := Finset.prod_nonneg fun p hp => (local_nonneg (hs p hp).2).1
  rw [density_product s hs,correction_product s hs,Finset.prod_mul_distrib,←mul_assoc,←sq,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn,sqrt_factors s (fun p h => (hs p h).2)]

def meanFactor (half : Bool) (f : ℕ) : ℝ :=
  if half then Real.sqrt (density f*correction f) else density f

/-- The local density and spacing factors of the mean-square argument are
exactly the two weights occurring in the certified conductor table. -/
theorem mean_weight (half : Bool) (k : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p) :
    ((modulus s).totient:ℝ)*meanFactor half (modulus s)*Real.log (modulus s:ℝ)^k =
      momentWeight half k s := by
  rw [modulus_totient_real s (fun p h => (hs p h).1),modulus_log s (fun p h => (hs p h).1)]
  unfold momentWeight primeCost meanFactor
  cases half
  · simp only [Bool.false_eq_true,ite_false,mul_one,density_product s hs,Finset.prod_mul_distrib]
    ring
  · simp only [ite_true,root_product s hs,Finset.prod_mul_distrib]
    ring

end
end ChenSections.LowerSwitchedProofDensity
