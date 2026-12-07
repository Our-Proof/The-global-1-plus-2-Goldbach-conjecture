import Section4.Final
import Section4.ArithmeticSieve
import Section4.Normalization

/-!
A stronger final interface: the weighted comparison, prime-factor classification,
and positive Euler normalization are now PROVED, rather than fields of an input.
What remains unproved is the source-specific uniform analytic lower/upper bounds
(and a binding of the cutoffs to each selected certificate strategy).
There is deliberately no instance of `ConcreteAnalyticBounds` in this project.
-/
namespace Section4
open scoped BigOperators Classical
noncomputable section

/-- The ordinary prime sum AFTER removal of the unit and proper prime powers.
The analytic estimate must justify those corrections before supplying a bound. -/
def ordinaryPrimeSum (quadratic : Bool) (N : ℕ) (z y : ℝ) : ℝ :=
  ∑ p ∈ primeCandidates N,
    arithSieveCoefficient z y (N - p) * primeWeight quadratic N p

/-- The positive part of the actual unwanted three-distinct-prime contribution. -/
def positiveTripleSum (quadratic : Bool) (N : ℕ) (z y : ℝ) : ℝ :=
  ∑ p ∈ primeCandidates N,
    if TripleComplement (N - p) then
      max (arithSieveCoefficient z y (N - p)) 0 * primeWeight quadratic N p else 0

/-- `X * V_N(z)` in the two polynomial-weight cases. -/
def normalizingMass (quadratic : Bool) (N : ℕ) (z : ℝ) : ℝ :=
  if quadratic then ((N : ℝ) / 6) * eulerProduct N z
  else ((N : ℝ) / 2) * eulerProduct N z

theorem normalizingMass_pos (quadratic : Bool) {N : ℕ} (hN : 0 < N) (z : ℝ) :
    0 < normalizingMass quadratic N z := by
  cases quadratic
  · exact triangular_euler_normalization_pos N z hN
  · exact quadratic_euler_normalization_pos N z hN

/-- The exact upper logarithmic endpoint, not its rounded printed label. -/
def cellUpper (c : Cell) : ℝ := (c.hi : ℝ) / endpointScale

theorem log_le_cellUpper {c : Cell} {N : ℕ} (h : InCell c N) :
    Real.log (N : ℝ) ≤ cellUpper c := by
  have hs : (0 : ℝ) < endpointScale := by exact_mod_cast endpointScale_pos
  apply (le_div_iff₀ hs).2
  simpa only [mul_comm] using h.2

theorem nat_pos_of_log_ge_43 {N : ℕ} (h : 43 ≤ Real.log (N : ℝ)) : 0 < N := by
  by_contra hn
  have heq : N = 0 := by omega
  subst N
  norm_num at h

theorem ordinary_sub_triples_le_desired (quadratic : Bool) (N : ℕ)
    {z y b : ℝ} (hz : 1 ≤ z) (hzy : z < y)
    (hN : (N : ℝ) ≤ Real.exp b) (hcut : Real.exp b < z * y ^ 3) :
    ordinaryPrimeSum quadratic N z y - positiveTripleSum quadratic N z y ≤
      desiredWeight quadratic N :=
  arith_prime_weighted_deduction quadratic N hz hzy hN hcut

/-- Exactly where the unformalized analytic work remains.

The hypotheses refer to concrete prime sums and the actual Euler normalization.
No generic desired-weight inequality or factor-classification oracle is a field.
The three printed upper terms jointly bound the positive unwanted triple weight.
The source's ordinary bound must include its unit/prime-power corrections.
-/
structure ConcreteAnalyticBounds where
  z : Cell → ℝ
  y : Cell → ℝ
  z_ge_one : ∀ c ∈ paperCells, 1 ≤ z c
  z_lt_y : ∀ c ∈ paperCells, z c < y c
  cutoff : ∀ c ∈ paperCells, Real.exp (cellUpper c) < z c * y c ^ 3
  ordinary_lower : ∀ c ∈ paperCells, ∀ N, Even N → InCell c N →
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (z c) (y c) /
        normalizingMass (quadraticCell c) N (z c)
  triples_upper : ∀ c ∈ paperCells, ∀ N, Even N → InCell c N →
    positiveTripleSum (quadraticCell c) N (z c) (y c) /
      normalizingMass (quadraticCell c) N (z c) ≤
        (c.principal : ℝ) / valueScale + (c.character : ℝ) / valueScale +
          (c.endpoint : ℝ) / valueScale

/-- All finite/arithmetic stages are closed. The uniform analytic estimates
remain an explicit required argument; this is NOT an unconditional theorem. -/
theorem section_four_of_concrete_bounds (bounds : ConcreteAnalyticBounds) : Proposition41 := by
  intro N hEven hlo hhi
  have hN : 0 < N := nat_pos_of_log_ge_43 hlo
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨c, hc, hIn, hmargin⟩ := paper_covers_real (Real.log (N : ℝ)) hlo hhi
  have hNupper : (N : ℝ) ≤ Real.exp (cellUpper c) := by
    calc
      (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNR).symm
      _ ≤ Real.exp (cellUpper c) := Real.exp_le_exp.mpr (log_le_cellUpper hIn)
  have hscale := normalizingMass_pos (quadraticCell c) hN (bounds.z c)
  have hcomparison := ordinary_sub_triples_le_desired (quadraticCell c) N
    (bounds.z_ge_one c hc) (bounds.z_lt_y c hc) hNupper (bounds.cutoff c hc)
  have hnormalized := div_le_div_of_nonneg_right hcomparison hscale.le
  rw [sub_div] at hnormalized
  have hbudget := c.scaled_margin_pos valueScale valueScale_pos hmargin
  have hordinary := bounds.ordinary_lower c hc N hEven hIn
  have htriples := bounds.triples_upper c hc N hEven hIn
  have hpositive : 0 < desiredWeight (quadraticCell c) N /
      normalizingMass (quadraticCell c) N (bounds.z c) := by
    linarith
  exact representation_of_desiredWeight_pos (quadraticCell c) N
    (pos_of_normalized_pos hscale hpositive)

theorem section_four_additive_of_concrete_bounds (bounds : ConcreteAnalyticBounds)
    (N : ℕ) (he : Even N) (hlo : 43 ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ 4600) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧ N = p + q * r :=
  representation_additive (section_four_of_concrete_bounds bounds N he hlo hhi)

end
end Section4
