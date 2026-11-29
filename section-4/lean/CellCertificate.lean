import Std

/-! Endpoints are integers in units of 1/256 of log N. The five budget fields
are integers in units of 10⁻⁹ of the normalized sieve weight. -/
namespace SectionFour

structure Cell where
  lo : Nat
  hi : Nat
  budget : Nat
  principal : Nat
  characters : Nat
  endpoint : Nat
  net : Nat
  logZ256 : Nat
  logY256 : Nat
  quadratic : Bool
  runNumber : Nat
  optionLine : Nat
  volumeLower9 : Nat

def Cell.cost (c : Cell) := c.principal + c.characters + c.endpoint

def Cell.Valid (c : Cell) : Prop :=
  c.lo < c.hi ∧ c.cost + 11896 ≤ c.budget ∧
  c.budget ≤ c.cost + c.net ∧ c.cost + c.net < c.budget + 4

/-- Logarithmic form of the two cutoffs in the ordinary sieve, equation (3). -/
def Cell.Admissible (c : Cell) : Prop :=
  c.logZ256 < c.logY256 ∧ c.hi < c.logZ256 + 3 * c.logY256 ∧ 0 < c.volumeLower9

instance (c : Cell) : Decidable c.Admissible := by unfold Cell.Admissible; infer_instance

instance (c : Cell) : Decidable c.Valid := by unfold Cell.Valid; infer_instance

inductive Table where
  | cell (c : Cell)
  | join (left right : Table)

def Table.first : Table → Nat
  | .cell c => c.lo
  | .join l _ => l.first

def Table.last : Table → Nat
  | .cell c => c.hi
  | .join _ r => r.last

def Table.check : Table → Bool
  | .cell c => decide (c.Valid ∧ c.Admissible)
  | .join l r => l.check && r.check && (l.last == r.first)

def Table.contains : Table → Cell → Prop
  | .cell d, c => d = c
  | .join l r, c => l.contains c ∨ r.contains c

/-- Each elementary closed interval from k to k+1 lies in one recorded cell,
with the complete set of cost terms and the net taken from the same option. -/
theorem Table.covers (t : Table) (ht : t.check = true) (k : Nat)
    (lo : t.first ≤ k) (hi : k < t.last) :
    ∃ c, t.contains c ∧ c.lo ≤ k ∧ k + 1 ≤ c.hi ∧ c.Valid := by
  induction t with
  | cell c => exact ⟨c, rfl, lo, hi, (of_decide_eq_true ht).1⟩
  | join l r ihl ihr =>
    simp only [Table.check, Bool.and_eq_true, beq_iff_eq] at ht
    by_cases h : k < l.last
    · obtain ⟨c, hm, hc⟩ := ihl ht.1.1 lo h
      exact ⟨c, Or.inl hm, hc⟩
    · have hr : r.first ≤ k := by rw [← ht.2]; omega
      obtain ⟨c, hm, hc⟩ := ihr ht.1.2 hr hi
      exact ⟨c, Or.inr hm, hc⟩

theorem Table.admissible_of_mem (t : Table) (ht : t.check = true) {c : Cell}
    (hm : t.contains c) : c.Admissible := by
  induction t with
  | cell d =>
    change d = c at hm
    subst c
    exact (of_decide_eq_true ht).2
  | join l r ihl ihr =>
    simp only [Table.check, Bool.and_eq_true] at ht
    exact hm.elim (ihl ht.1.1) (ihr ht.1.2)

end SectionFour
