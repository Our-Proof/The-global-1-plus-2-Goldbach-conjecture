import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The arithmetic target and the ACTUAL weighted finite count.
A positive value of this count implies a prime-plus-prime or
prime-plus-two-DISTINCT-primes representation, by construction. -/
namespace Section4
open scoped BigOperators Classical
noncomputable section

/-- The stronger, squarefree-semiprime conclusion used in Proposition 4.1. -/
def GoodComplement (m : ℕ) : Prop :=
  m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r

def HasRepresentation (N : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p < N ∧ GoodComplement (N - p)

/-- Both source weights.  The cell, rather than a rounded value of log N,
selects the weight; either weight may be used at the shared endpoint 106. -/
def primeWeight (quadratic : Bool) (N p : ℕ) : ℝ :=
  if quadratic then
    Real.log (p : ℝ) * ((p : ℝ) / N) * (1 - (p : ℝ) / N)
  else Real.log (p : ℝ) * (1 - (p : ℝ) / N)

/-- A genuine sum over natural primes, not an unconstrained score variable.
The coprimality restriction matches the ordinary sieve and only strengthens
the existence conclusion. -/
def desiredWeight (quadratic : Bool) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter
    (fun p => p.Prime ∧ p.Coprime N ∧ GoodComplement (N - p)), primeWeight quadratic N p

/-- Existence needs no positivity assumption on the individual summands:
if there were no representation the indexing set would be empty. -/
theorem representation_of_desiredWeight_pos (quadratic : Bool) (N : ℕ)
    (h : 0 < desiredWeight quadratic N) : HasRepresentation N := by
  classical
  by_contra hn
  have he : (Finset.range N).filter
      (fun p => p.Prime ∧ p.Coprime N ∧ GoodComplement (N - p)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hrange, hpprime, _, hgood⟩ := Finset.mem_filter.mp hp
    exact hn ⟨p, hpprime, Finset.mem_range.mp hrange, hgood⟩
  simp [desiredWeight, he] at h

/-- The existential conclusion written without natural subtraction. -/
theorem representation_additive {N : ℕ} (h : HasRepresentation N) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧ N = p + q * r := by
  obtain ⟨p, hp, hplt, hgood⟩ := h
  rcases hgood with hq | ⟨q, r, hq, hr, hqr, heq⟩
  · exact Or.inl ⟨p, N - p, hp, hq, (Nat.add_sub_of_le hplt.le).symm⟩
  · exact Or.inr ⟨p, q, r, hp, hq, hr, hqr, by omega⟩

end
end Section4
