import SectionFourRows
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SectionFour

/-- The record's closed interval in the variable log N. -/
def Cell.Covers (c : Cell) (x : ℝ) : Prop :=
  (c.lo : ℝ) / 256 ≤ x ∧ x ≤ (c.hi : ℝ) / 256

/-- The exact closed-interval coverage also holds over the reals, including both
outer endpoints. At a common boundary either adjacent cell suffices. -/
theorem Table.covers_real (t : Table) (ht : t.check = true) (x : ℝ)
    (hlo : (t.first : ℝ) / 256 ≤ x) (hhi : x ≤ (t.last : ℝ) / 256) :
    ∃ c, t.contains c ∧ c.Covers x ∧ c.Valid ∧ c.Admissible := by
  induction t with
  | cell c => exact ⟨c, rfl, ⟨hlo, hhi⟩, of_decide_eq_true ht⟩
  | join l r ihl ihr =>
    simp only [Table.check, Bool.and_eq_true, beq_iff_eq] at ht
    by_cases hx : x ≤ (l.last : ℝ) / 256
    · obtain ⟨c, hm, hc⟩ := ihl ht.1.1 hlo hx
      exact ⟨c, Or.inl hm, hc⟩
    · have hright : (r.first : ℝ) / 256 ≤ x := by
        rw [← ht.2]
        exact (lt_of_not_ge hx).le
      obtain ⟨c, hm, hc⟩ := ihr ht.1.2 hright hhi
      exact ⟨c, Or.inr hm, hc⟩

theorem sectionFourCoverage_real (x : ℝ) (hlo : 43 ≤ x) (hhi : x ≤ 4600) :
    ∃ c, records.contains c ∧ c.Covers x ∧ c.Valid ∧ c.Admissible := by
  apply records.covers_real records_checked.2.2 x
  · rw [records_checked.1]
    norm_num
    exact hlo
  · rw [records_checked.2.1]
    norm_num
    exact hhi

/-- In ordinary sieve-weight units, each valid record guarantees this positive
multiple of its normalizer, provided the ordinary and three switched estimates
apply to the same choice of parameters. -/
theorem Cell.scaled_margin_le {c : Cell} (hc : c.Valid)
    {scale ordinary principal characters endpoint weight : ℝ} (hscale : 0 ≤ scale)
    (ho : scale * (c.budget : ℝ) / 10^9 ≤ ordinary)
    (hp : principal ≤ scale * (c.principal : ℝ) / 10^9)
    (hh : characters ≤ scale * (c.characters : ℝ) / 10^9)
    (he : endpoint ≤ scale * (c.endpoint : ℝ) / 10^9)
    (hw : ordinary - principal - characters - endpoint ≤ weight) :
    scale * 11896 / 10^9 ≤ weight := by
  have hrecord : ((c.principal : ℝ) + c.characters + c.endpoint + 11896) ≤ c.budget := by
    exact_mod_cast (show c.principal + c.characters + c.endpoint + 11896 ≤ c.budget from hc.2.1)
  have hsum := mul_le_mul_of_nonneg_left hrecord hscale
  linarith only [hsum, ho, hp, hh, he, hw]

end SectionFour
