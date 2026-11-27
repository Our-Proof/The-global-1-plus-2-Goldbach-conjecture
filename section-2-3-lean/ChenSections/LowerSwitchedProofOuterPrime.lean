import ChenSections.LowerSwitchedProofOuterCertificate
import ChenSections.LowerSwitchedProofOuterChecks
import ChenSections.SharedWindowsOuterAdapter

namespace ChenSections.LowerSwitchedProofOuterPrime

open LowerSwitchedProofOuter LowerSwitchedProofOuterCertificate
open scoped BigOperators

/-- The sharp doubly continuous contribution, integrated against the actual
short-prime discrete measure, over either or both of the first-cell windows. -/
theorem sharp_outer_bound (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ 65/16 < Real.log q ∧ Real.log q ≤ 12.625) :
    (∑ q ∈ Q, sharpOuterTerm (Real.log q)/(q:ℝ)) < 0.161334 :=
  sharp_outer_bound_of_prime_bins (fun i hi => WindowSieve.outer_prime_masses i hi) Q hQ

end ChenSections.LowerSwitchedProofOuterPrime
