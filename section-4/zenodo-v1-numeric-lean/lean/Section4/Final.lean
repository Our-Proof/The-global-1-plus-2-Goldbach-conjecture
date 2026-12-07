import Section4.CertificateResults
import Section4.Representation
import Section4.Bounds

/-!
A precise conditional interface, NOT an unconditional proof of Proposition 4.1.

The missing object is `UniformAnalyticBounds`.  It asks for the source's
ordinary/switched estimates and their link to an actual weighted sum, uniformly
on every selected closed cell.  There is deliberately NO axiom, opaque oracle,
or fabricated inhabitant of this structure in this project.
-/
namespace Section4
noncomputable section

/-- A selected cell contains the exact real logarithm of a natural number. -/
def InCell (c : Cell) (N : ℕ) : Prop :=
  c.Contains ((endpointScale : ℝ) * Real.log (N : ℝ))

/-- Explicit obligations not discharged by checking printed numeric receipts.
All four real masses are in units of the same strictly positive normalizer.
The source intends this normalizer to be X * V_N(z). -/
structure UniformAnalyticBounds where
  normalizer : Cell → ℕ → ℝ
  ordinaryMass : Cell → ℕ → ℝ
  principalMass : Cell → ℕ → ℝ
  characterMass : Cell → ℕ → ℝ
  endpointMass : Cell → ℕ → ℝ
  normalizer_pos : ∀ c ∈ paperCells, ∀ N, Even N → InCell c N →
    0 < normalizer c N
  ordinary_lower : ∀ c ∈ paperCells, ∀ N, Even N → InCell c N →
    (c.ordinary : ℝ) / valueScale ≤ ordinaryMass c N
  principal_upper : ∀ c ∈ paperCells, ∀ N, Even N → InCell c N →
    principalMass c N ≤ (c.principal : ℝ) / valueScale
  character_upper : ∀ c ∈ paperCells, ∀ N, Even N → InCell c N →
    characterMass c N ≤ (c.character : ℝ) / valueScale
  endpoint_upper : ∀ c ∈ paperCells, ∀ N, Even N → InCell c N →
    endpointMass c N ≤ (c.endpoint : ℝ) / valueScale
  sieve_comparison : ∀ c ∈ paperCells, ∀ N, Even N → InCell c N →
    ordinaryMass c N - principalMass c N - characterMass c N - endpointMass c N ≤
      desiredWeight (quadraticCell c) N / normalizer c N

/-- The precise arithmetic assertion of the paper's Proposition 4.1. -/
def Proposition41 : Prop :=
  ∀ N : ℕ, Even N → 43 ≤ Real.log (N : ℝ) → Real.log (N : ℝ) ≤ 4600 →
    HasRepresentation N

/-- The concrete numeric data and a completed uniform analytic bridge imply
Proposition 4.1.  The analytic bridge remains an EXPLICIT ARGUMENT. -/
theorem section_four_of_uniform_bounds (bounds : UniformAnalyticBounds) : Proposition41 := by
  intro N hEven hlo hhi
  obtain ⟨c, hc, hIn, hmargin⟩ := paper_covers_real (Real.log (N : ℝ)) hlo hhi
  have hb := c.scaled_margin_pos valueScale valueScale_pos hmargin
  have hnormalized : 0 < desiredWeight (quadraticCell c) N / bounds.normalizer c N :=
    desired_pos_of_budget
      (bounds.ordinary_lower c hc N hEven hIn)
      (bounds.principal_upper c hc N hEven hIn)
      (bounds.character_upper c hc N hEven hIn)
      (bounds.endpoint_upper c hc N hEven hIn) hb
      (bounds.sieve_comparison c hc N hEven hIn)
  have hpositive : 0 < desiredWeight (quadraticCell c) N :=
    pos_of_normalized_pos (bounds.normalizer_pos c hc N hEven hIn) hnormalized
  exact representation_of_desiredWeight_pos (quadraticCell c) N hpositive

theorem section_four_additive_of_uniform_bounds (bounds : UniformAnalyticBounds)
    (N : ℕ) (he : Even N) (hlo : 43 ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ 4600) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧ N = p + q * r :=
  representation_additive (section_four_of_uniform_bounds bounds N he hlo hhi)

end
end Section4
