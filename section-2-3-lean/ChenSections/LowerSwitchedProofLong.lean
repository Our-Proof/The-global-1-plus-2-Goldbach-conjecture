import ChenSections.LowerSwitchedProofShort
import ChenSections.LowerSwitchedProofConductors

/-! The two first-cell long-prime estimates to be supplied by the explicit
formula. Both sums use the original prime window, character and critical line. -/

namespace ChenSections.LowerSwitchedProofLong

open LowerSwitchedProofProjection LowerSwitchedProofCharacters LowerSwitchedProofShort PrimitiveCharacters
open scoped Classical
noncomputable section

def LongColumnEstimate (N : ℕ) (left c d : ℝ) : Prop :=
  ∀ f ∈ ((sievePrimes N).powerset.erase ∅), ∀ χ ∈ primitiveFamily (modulus f), ∀ v : ℝ,
    ‖longColumn N χ left v‖ ≤ c+d*(Real.log (modulus f:ℝ)+Real.log (4+|v|))

def FirstLongColumnEstimate (N : ℕ) : Prop := LongColumnEstimate N (65/16) 1.60 0.80

def SecondLongColumnEstimate (N : ℕ) : Prop := LongColumnEstimate N 9 1.21 0.55

/-- Every primitive character called by either window has conductor above one. -/
theorem primitive_nonprincipal {N : ℕ} {f : Finset ℕ} (hf : f ∈ ((sievePrimes N).powerset.erase ∅))
    {χ : DirichletCharacter ℂ (modulus f)} (hχ : χ ∈ primitiveFamily (modulus f)) : χ ≠ 1 := by
  intro he
  have hpos : 0 < modulus f := Finset.prod_pos (fun p hp =>
    (small_prime ((Finset.mem_powerset.mp (Finset.mem_erase.mp hf).2) hp)).1.pos)
  let : NeZero (modulus f) := ⟨hpos.ne'⟩
  have hprim := (Finset.mem_filter.mp hχ).2
  rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hprim
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hf).1
  have hprime := (small_prime ((Finset.mem_powerset.mp (Finset.mem_erase.mp hf).2) hp)).1
  have hdiv : p ∣ modulus f := Finset.dvd_prod_of_mem id hp
  rw [←hprim] at hdiv
  exact hprime.not_dvd_one hdiv

end
end ChenSections.LowerSwitchedProofLong
