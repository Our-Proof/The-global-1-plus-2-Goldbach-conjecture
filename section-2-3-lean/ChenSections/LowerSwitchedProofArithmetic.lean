import ChenSections.LowerSwitchedProofConductors
import ChenSections.LowerSwitchedProofFactorization

/-! The full arithmetic-to-Mellin identity for the actual ordered switched sum. -/

namespace ChenSections.LowerSwitchedProofArithmetic

open LowerSwitchedProof LowerSwitchedProofProjection LowerSwitchedProofCharacters
open LowerSwitchedProofConductors LowerSwitchedProofFactorization
open PrimitiveCharacters SquarefreeCharacters
open scoped Classical BigOperators
noncomputable section

private theorem primitive_sum (N n : ℕ) {s : Finset ℕ} (hs : s ⊆ sievePrimes N) :
    ((modulus s).totient:ℂ) * primitiveInner (modulus s) N n =
      ∑ χ ∈ primitiveFamily (modulus s), star (χ (N:ZMod (modulus s)))*χ (n:ZMod (modulus s)) := by
  have hpos : 0 < modulus s := Finset.prod_pos fun p hp => (small_prime (hs hp)).1.pos
  have hn : ((modulus s).totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hpos).ne'
  simp only [primitiveInner,Int.cast_natCast]
  field_simp

theorem enlargedSum_eq_characters (N : ℕ) : (enlargedSum N:ℂ) =
    ∑ f ∈ (sievePrimes N).powerset, conductorCoefficient N f *
      ∑ χ ∈ primitiveFamily (modulus f), star (χ (N:ZMod (modulus f))) * characterMass N χ := by
  let A := fun t : Triple => (amplitude N t : ℂ)
  let P := enlargedTriples N
  have he (t : Triple) (ht : t ∈ P) : (enlargedTerm N t:ℂ) =
      ∑ f ∈ (sievePrimes N).powerset, conductorCoefficient N f *
        ∑ χ ∈ primitiveFamily (modulus f), star (χ (N:ZMod (modulus f))) *
          (A t * χ (product t:ZMod (modulus f))) := by
    have hweight : enlargedTerm N t = amplitude N t * sieveWeight N (N-product t) := by
      unfold enlargedTerm amplitude
      ring
    rw [hweight,Complex.ofReal_mul]
    by_cases ha : amplitude N t = 0
    · simp [A,ha]
    have hprod := (Finset.mem_filter.mp ht).2.2.2.2.1
    rw [sieve_primitive_expansion N (product t) hprod.le (amplitude_coprime ht ha),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    rw [primitive_sum _ _ (Finset.mem_powerset.mp hf)]
    rw [mul_left_comm,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro χ hχ
    dsimp [A]
    ring
  unfold enlargedSum
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ t ∈ P, ∑ f ∈ (sievePrimes N).powerset, conductorCoefficient N f *
        ∑ χ ∈ primitiveFamily (modulus f), star (χ (N:ZMod (modulus f))) *
          (A t * χ (product t:ZMod (modulus f))) := Finset.sum_congr rfl he
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f hf
      rw [←Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [←Finset.mul_sum]
      rfl

/-- No analytic estimate enters this identity. All primitive characters,
the dependence of their coefficients on N, and both prime windows are explicit. -/
theorem enlargedSum_eq_mellin {N : ℕ} (hN : 0 < N) : (enlargedSum N:ℂ) =
    ∑ f ∈ (sievePrimes N).powerset, conductorCoefficient N f *
      ∑ χ ∈ primitiveFamily (modulus f), star (χ (N:ZMod (modulus f))) *
        (((Real.log N/4:ℝ):ℂ) * (primeIntegral N χ (65/16) 9 + primeIntegral N χ 9 12.625)) := by
  rw [enlargedSum_eq_characters]
  simp_rw [characterMass_eq _ hN]

end
end ChenSections.LowerSwitchedProofArithmetic
