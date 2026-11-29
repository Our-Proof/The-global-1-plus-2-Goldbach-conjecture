import CellSieveAssembly
import ChenSections.MiddleOrdinary

/-! Proper-power and unit-complement losses for the ordinary estimate of
Section 4, with the smoothing prescribed by the selected cell. -/
namespace SectionFour

open ChenSections.MiddleOrdinary ChenSections.Manuscript

/-- Maximum of the weight shape before the logarithmic prime weight. -/
noncomputable def Cell.shapeCap (c : Cell) : ℝ := if c.quadratic then 1/4 else 1

/-- Unnormalized cost of deleting proper powers and the unit complement. -/
noncomputable def Cell.deletionLoss (c : Cell) (N : ℕ) : ℝ :=
  c.shapeCap * ((N.sqrt : ℝ) + 1) * Real.log N


theorem Cell.rawScore_le_ordinaryTotal (c : Cell) {N : ℕ} (hN : 0 < N) (he : Even N) :
    rawScore N c.sieveZ c.sieveY (c.shape N) ≤ c.ordinaryTotal N (c.primeWeight N) +
      (if c.quadratic then (1/4 : ℝ) else 1) * ((N.sqrt : ℝ) + 1) * Real.log N := by
  exact rawScore_le_prime_add hN he _ _ _ (by split <;> norm_num)
    (fun t _ ht => c.shape_bounds hN ht.le)

/-- The manuscript reserves three endpoint contributions. The deletion of the
proper powers and unit together with one remaining square-sampling charge
fits the allowance 3 M sqrt(N) log(N). -/
theorem Cell.deletionLoss_add_sampling_le (c : Cell) {N : ℕ} (hN : 0 < N) :
    c.deletionLoss N + c.shapeCap * Real.sqrt N * Real.log N ≤
      3 * c.shapeCap * Real.sqrt N * Real.log N := by
  have hs : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hn : (N.sqrt : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hcap : 0 ≤ c.shapeCap := by unfold Cell.shapeCap; split <;> norm_num
  have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  unfold Cell.deletionLoss
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hl
  calc
    _ = c.shapeCap * ((N.sqrt : ℝ) + 1 + Real.sqrt N) := by ring
    _ ≤ c.shapeCap * (3 * Real.sqrt N) := mul_le_mul_of_nonneg_left (by linarith) hcap
    _ = _ := by ring

private theorem log_endpoint_mono {a L : ℝ} (ha : 2 ≤ a) (h : a ≤ L) :
    L * Real.exp (-L/2) ≤ a * Real.exp (-a/2) := by
  let d := (L-a)/2
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hL : L ≤ a * Real.exp d := by
    calc
      L = a + 2*d := by dsimp [d]; ring
      _ ≤ a*(d+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hd]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (by linarith)
  calc
    _ ≤ (a * Real.exp d) * Real.exp (-L/2) :=
      mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [d]; ring

/-- Verifier ordinary.py uses the lower cell endpoint a, a positive lower
bound v on V_N(z), and denominator d = 6 or 2. Its normalized common
allowance (3 M d a/v) exp(-a/2) covers the deletion and sampling costs. -/
theorem Cell.deletionLoss_add_sampling_le_allowance (c : Cell) {N : ℕ} (hN : 0 < N)
    {a v : ℝ} (ha : 2 ≤ a) (haN : a ≤ Real.log N) (hv : 0 < v)
    (hvN : v ≤ c.sieveVolume N) :
    c.deletionLoss N + c.shapeCap * Real.sqrt N * Real.log N ≤
      c.normalization N * ((3 * c.shapeCap * (if c.quadratic then 6 else 2) * a / v) *
        Real.exp (-a/2)) := by
  let d : ℝ := if c.quadratic then 6 else 2
  have hd : 0 < d := by dsimp [d]; split <;> norm_num
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc : 0 ≤ c.shapeCap := by unfold Cell.shapeCap; split <;> norm_num
  have hroot : Real.sqrt N = (N : ℝ) * Real.exp (-Real.log N/2) := by
    rw [← Real.exp_log hn, ← Real.exp_half, ← Real.exp_add]
    congr 1
    rw [Real.log_exp]
    ring
  let top := 3 * c.shapeCap * (N : ℝ) * a * Real.exp (-a/2)
  have ht : 0 ≤ top := by dsimp [top]; positivity
  calc
    _ ≤ 3 * c.shapeCap * Real.sqrt N * Real.log N := c.deletionLoss_add_sampling_le hN
    _ = (3 * c.shapeCap * (N : ℝ)) * (Real.log N * Real.exp (-Real.log N/2)) := by
      rw [hroot]; ring
    _ ≤ (3 * c.shapeCap * (N : ℝ)) * (a * Real.exp (-a/2)) :=
      mul_le_mul_of_nonneg_left (log_endpoint_mono ha haN) (by positivity)
    _ = top := by dsimp [top]; ring
    _ ≤ top * (c.sieveVolume N / v) :=
      le_mul_of_one_le_right ht ((one_le_div hv).mpr hvN)
    _ = _ := by
      change top * (c.sieveVolume N / v) = ((N : ℝ) / d * c.sieveVolume N) *
        ((3 * c.shapeCap * d * a / v) * Real.exp (-a/2))
      dsimp only [top]
      field_simp

/-- The published switch budget already includes the ordinary deletion.
A lower bound before deleting proper powers and the unit must exceed the
printed budget by this loss, in unnormalized units. The three printed
switched upper bounds refer to the prime-only exceptional triples. -/
def Cell.RawSieveEstimates (c : Cell) (N : ℕ) : Prop :=
  c.normalization N * (c.budget : ℝ) / 10^9 + c.deletionLoss N ≤
    rawScore N c.sieveZ c.sieveY (c.shape N) ∧
  c.tripleTotal N (c.primeWeight N) ≤ c.normalization N * (c.principal : ℝ) / 10^9 +
    c.normalization N * (c.characters : ℝ) / 10^9 + c.normalization N * (c.endpoint : ℝ) / 10^9

theorem Cell.sieveEstimates_of_raw (c : Cell) {N : ℕ} (hN : 0 < N) (he : Even N)
    (h : c.RawSieveEstimates N) : c.SieveEstimates N (c.primeWeight N) := by
  refine ⟨?_,h.2⟩
  have hraw : rawScore N c.sieveZ c.sieveY (c.shape N) ≤
      c.ordinaryTotal N (c.primeWeight N) + c.deletionLoss N := c.rawScore_le_ordinaryTotal hN he
  exact le_of_add_le_add_right (h.1.trans hraw)

/-- Global 1+2 from the low and high range inputs, finite binary verification
and the raw ordinary lower bound and switched upper bound of each middle cell. -/
theorem all_even_of_raw_cell_estimates
    (lower : LowerProposition) (upper : UpperProposition)
    (finite : ∀ N : ℕ, 4 ≤ N → N ≤ 4000000000000000000 → Even N →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N)
    (estimates : ∀ N : ℕ, Even N → 43 < Real.log N → Real.log N < 4600 →
      ∀ c, records.contains c → c.Covers (Real.log N) → c.Valid → c.Admissible →
        c.RawSieveEstimates N) :
    ∀ N : ℕ, 4 ≤ N → Even N → HasRepresentation N := by
  apply all_even_of_cell_estimates lower upper finite
  intro N he hlo hhi c hm hx hv ha
  have hN : 0 < N := by
    by_contra! hn
    have hz : N = 0 := by omega
    simp [hz] at hlo
    linarith
  exact c.sieveEstimates_of_raw hN he (estimates N he hlo hhi c hm hx hv ha)

end SectionFour
