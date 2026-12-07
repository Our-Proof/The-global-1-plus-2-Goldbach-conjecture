import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
Exact, integer-encoded certificates for the closed cells of Section 4.
This file checks recorded numbers.  It does NOT assert that the recorded
numbers bound any analytic quantity.  That separate obligation is explicit
in `Section4.Final`.
-/
namespace Section4

structure Cell where
  lo : ℕ
  hi : ℕ
  ordinary : ℤ
  principal : ℤ
  character : ℤ
  endpoint : ℤ
  deriving DecidableEq, Repr

def Cell.margin (c : Cell) : ℤ :=
  c.ordinary - c.principal - c.character - c.endpoint

def Cell.Contains (c : Cell) (x : ℝ) : Prop :=
  (c.lo : ℝ) ≤ x ∧ x ≤ (c.hi : ℝ)

/-- Endpoint equality, nonempty cells, and strictly positive printed margins.
All arithmetic evaluated here is exact natural/integer arithmetic. -/
def checkChain : List Cell → ℕ → ℕ → Bool
  | [], start, finish => decide (start = finish)
  | c :: cs, start, finish =>
      decide (c.lo = start ∧ c.lo < c.hi ∧ 0 < c.margin) &&
        checkChain cs c.hi finish

/-- A successfully checked, nondegenerate chain covers EVERY real point of
its closed interval, not merely the rational endpoints or sampled points. -/
theorem checkChain_covers (cs : List Cell) (start finish : ℕ)
    (hcheck : checkChain cs start finish = true) (hne : start < finish)
    (x : ℝ) (hlo : (start : ℝ) ≤ x) (hhi : x ≤ (finish : ℝ)) :
    ∃ c ∈ cs, c.Contains x ∧ 0 < c.margin := by
  induction cs generalizing start with
  | nil =>
      simp only [checkChain, decide_eq_true_eq] at hcheck
      omega
  | cons c cs ih =>
      simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨heq, hlt, hmargin⟩, htail⟩ := hcheck
      by_cases hx : x ≤ (c.hi : ℝ)
      · refine ⟨c, by simp, ?_, hmargin⟩
        exact ⟨by simpa [heq] using hlo, hx⟩
      · have hcx : (c.hi : ℝ) < x := lt_of_not_ge hx
        have hcf : c.hi < finish := by
          exact_mod_cast (lt_of_lt_of_le hcx hhi)
        obtain ⟨d, hd, hdcontains, hdmargin⟩ :=
          ih c.hi htail hcf hcx.le
        exact ⟨d, by simp [hd], hdcontains, hdmargin⟩

/-- Reading a positive integer margin in a positive real scale preserves
strict positivity.  No binary floating point is involved. -/
theorem Cell.scaled_margin_pos (c : Cell) (scale : ℕ)
    (hscale : 0 < scale) (hmargin : 0 < c.margin) :
    0 < (c.ordinary : ℝ) / scale - (c.principal : ℝ) / scale -
      (c.character : ℝ) / scale - (c.endpoint : ℝ) / scale := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast hscale
  have hm : (0 : ℝ) < (c.margin : ℝ) := by exact_mod_cast hmargin
  have heq : (c.ordinary : ℝ) / scale - (c.principal : ℝ) / scale -
      (c.character : ℝ) / scale - (c.endpoint : ℝ) / scale =
      (c.margin : ℝ) / scale := by
    simp only [Cell.margin, Int.cast_sub]
    ring
  rw [heq]
  exact div_pos hm hs

end Section4
