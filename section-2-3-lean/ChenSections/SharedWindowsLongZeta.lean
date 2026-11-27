import ChenSections.SharedWindowsLongPrincipal
import ChenSections.IntegratedZetaPerronFormula

namespace ChenSections.LongWindows

open Real Finset
noncomputable section

/-- The switched principal rectangle bound with the integrated zeta explicit
formula supplying the actual prime-counting error. -/
theorem principal_rectangle_bound [GeneralizedRiemannHypothesis] {L : ℝ} (hL0 : 0≤L) (hL : L≤43)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 65/16 < log q ∧ log q ≤ 12.625)
    (s t : ℕ → Finset ℕ)
    (hs : ∀ q ∈ Q, ∀ p ∈ s q, p.Prime ∧ 15.0875 ≤ log p ∧ log p < 24)
    (ht : ∀ q ∈ Q, ∀ p ∈ t q, p.Prime ∧ 15.0875 ≤ log p ∧ log p < 24) :
    (∑ q ∈ Q, (3*L/2)/(q:ℝ) * (∑ p ∈ s q, primeRampWeight p * ∑ r ∈ t q,
      primeRampWeight r * positiveProfile (L-log q-log p-log r))) < 0.169081 :=
  principal_prime_rectangles IntegratedZetaPerron.integrated_psi_bound hL0 hL Q hQ s t hs ht

end
end ChenSections.LongWindows
