import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Primitive contracts for Section 4 outward interval arithmetic

These are mathematical enclosure theorems, not a semantics proof of Python,
`Fraction`, or `Decimal`. The real layer handles arbitrary closed enclosures;
the integer layer proves the explicit formulas used in `bounds.py`, with an
arbitrary positive integer scale. Signed numerators are allowed throughout.

Every division contract requires a positive denominator (or a denominator
interval with positive lower endpoint). `positive` means `max 0`, not strict
positivity. The input enclosures are hypotheses, not numerical facts imported
from an external verifier. No assumption about a floating-point exponential
or logarithm is introduced. The source's endpoint-extraction methods and
formatting are not treated as enclosure-preserving operations.
-/

namespace Section4.IntervalArithmetic

set_option autoImplicit false

noncomputable section

/-- An interval need not be ordered by construction; `Encloses` supplies that fact. -/
structure Interval where
  lo : ℝ
  hi : ℝ

/-- Closed real endpoint enclosure. -/
def Encloses (a : Interval) (x : ℝ) : Prop := a.lo ≤ x ∧ x ≤ a.hi

/-- The four corners in `bounds.py`, grouped without changing their minimum. -/
def min4 {α : Type*} [LinearOrder α] (a b c d : α) : α := min (min a b) (min c d)

/-- The four corners in `bounds.py`, grouped without changing their maximum. -/
def max4 {α : Type*} [LinearOrder α] (a b c d : α) : α := max (max a b) (max c d)

theorem min4_le_first {α : Type*} [LinearOrder α] (a b c d : α) :
    min4 a b c d ≤ a := (min_le_left _ _).trans (min_le_left _ _)
theorem min4_le_second {α : Type*} [LinearOrder α] (a b c d : α) :
    min4 a b c d ≤ b := (min_le_left _ _).trans (min_le_right _ _)
theorem min4_le_third {α : Type*} [LinearOrder α] (a b c d : α) :
    min4 a b c d ≤ c := (min_le_right _ _).trans (min_le_left _ _)
theorem min4_le_fourth {α : Type*} [LinearOrder α] (a b c d : α) :
    min4 a b c d ≤ d := (min_le_right _ _).trans (min_le_right _ _)

theorem first_le_max4 {α : Type*} [LinearOrder α] (a b c d : α) :
    a ≤ max4 a b c d := (le_max_left _ _).trans (le_max_left _ _)
theorem second_le_max4 {α : Type*} [LinearOrder α] (a b c d : α) :
    b ≤ max4 a b c d := (le_max_right _ _).trans (le_max_left _ _)
theorem third_le_max4 {α : Type*} [LinearOrder α] (a b c d : α) :
    c ≤ max4 a b c d := (le_max_left _ _).trans (le_max_right _ _)
theorem fourth_le_max4 {α : Type*} [LinearOrder α] (a b c d : α) :
    d ≤ max4 a b c d := (le_max_right _ _).trans (le_max_right _ _)

namespace Interval

def add (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Interval) : Interval := ⟨-a.hi, -a.lo⟩
def sub (a b : Interval) : Interval := add a (neg b)
def mul (a b : Interval) : Interval :=
  ⟨min4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi),
   max4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)⟩
/-- Positive part: this does not claim that the result is strictly positive. -/
def positive (a : Interval) : Interval := ⟨max 0 a.lo, max 0 a.hi⟩
/-- The sign-dependent endpoint choices of `bounds.py.__truediv__`. -/
def div (a b : Interval) : Interval :=
  ⟨a.lo / (if 0 ≤ a.lo then b.hi else b.lo),
   a.hi / (if 0 ≤ a.hi then b.lo else b.hi)⟩

end Interval

theorem ordered_of_encloses {a : Interval} {x : ℝ} (h : Encloses a x) : a.lo ≤ a.hi :=
  h.1.trans h.2

theorem add_encloses {a b : Interval} {x y : ℝ}
    (hx : Encloses a x) (hy : Encloses b y) : Encloses (a.add b) (x + y) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem neg_encloses {a : Interval} {x : ℝ}
    (hx : Encloses a x) : Encloses a.neg (-x) :=
  ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem sub_encloses {a b : Interval} {x y : ℝ}
    (hx : Encloses a x) (hy : Encloses b y) : Encloses (a.sub b) (x - y) := by
  simpa only [Interval.sub, sub_eq_add_neg] using add_encloses hx (neg_encloses hy)

/-- A lower bound on all four corners is a lower bound throughout the rectangle. -/
theorem le_product_of_corners {a b c d x y L : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hac : L ≤ a * c) (had : L ≤ a * d)
    (hbc : L ≤ b * c) (hbd : L ≤ b * d) : L ≤ x * y := by
  by_cases hy0 : 0 ≤ y
  · apply le_trans _ (mul_le_mul_of_nonneg_right hx.1 hy0)
    by_cases ha0 : 0 ≤ a
    · exact hac.trans (mul_le_mul_of_nonneg_left hy.1 ha0)
    · exact had.trans (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge ha0))
  · apply le_trans _ (mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hy0))
    by_cases hb0 : 0 ≤ b
    · exact hbc.trans (mul_le_mul_of_nonneg_left hy.1 hb0)
    · exact hbd.trans (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hb0))

/-- An upper bound on all four corners is an upper bound throughout the rectangle. -/
theorem product_le_of_corners {a b c d x y U : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hac : a * c ≤ U) (had : a * d ≤ U)
    (hbc : b * c ≤ U) (hbd : b * d ≤ U) : x * y ≤ U := by
  by_cases hy0 : 0 ≤ y
  · apply le_trans (mul_le_mul_of_nonneg_right hx.2 hy0)
    by_cases hb0 : 0 ≤ b
    · exact (mul_le_mul_of_nonneg_left hy.2 hb0).trans hbd
    · exact (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hb0)).trans hbc
  · apply le_trans (mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hy0))
    by_cases ha0 : 0 ≤ a
    · exact (mul_le_mul_of_nonneg_left hy.2 ha0).trans had
    · exact (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge ha0)).trans hac

theorem mul_encloses {a b : Interval} {x y : ℝ}
    (hx : Encloses a x) (hy : Encloses b y) : Encloses (a.mul b) (x * y) := by
  constructor
  · exact le_product_of_corners hx hy
      (min4_le_first _ _ _ _) (min4_le_second _ _ _ _)
      (min4_le_third _ _ _ _) (min4_le_fourth _ _ _ _)
  · exact product_le_of_corners hx hy
      (first_le_max4 _ _ _ _) (second_le_max4 _ _ _ _)
      (third_le_max4 _ _ _ _) (fourth_le_max4 _ _ _ _)

theorem positive_encloses {a : Interval} {x : ℝ}
    (hx : Encloses a x) : Encloses a.positive (max 0 x) :=
  ⟨max_le_max le_rfl hx.1, max_le_max le_rfl hx.2⟩

theorem positive_encloses_of_nonneg {a : Interval} {x : ℝ}
    (hx : Encloses a x) (h0 : 0 ≤ x) : Encloses a.positive x := by
  simpa only [max_eq_right h0] using positive_encloses hx

/-- A genuinely positive lower endpoint certifies strict positivity. -/
theorem pos_of_lower_pos {a : Interval} {x : ℝ}
    (hx : Encloses a x) (hlo : 0 < a.lo) : 0 < x := hlo.trans_le hx.1

/-- Denominator lower endpoint positivity is required, including for negative numerators. -/
theorem div_encloses {a b : Interval} {x y : ℝ}
    (hx : Encloses a x) (hy : Encloses b y) (hb : 0 < b.lo) :
    Encloses (a.div b) (x / y) := by
  have hy0 : 0 < y := hb.trans_le hy.1
  have hbhi : 0 < b.hi := hy0.trans_le hy.2
  constructor
  · change a.lo / (if 0 ≤ a.lo then b.hi else b.lo) ≤ x / y
    apply le_trans _ (div_le_div_of_nonneg_right hx.1 hy0.le)
    by_cases ha : 0 ≤ a.lo
    · rw [if_pos ha]
      exact div_le_div_of_nonneg_left ha hy0 hy.2
    · rw [if_neg ha, div_le_div_iff₀ hb hy0]
      exact mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge ha)
  · change x / y ≤ a.hi / (if 0 ≤ a.hi then b.lo else b.hi)
    apply le_trans (div_le_div_of_nonneg_right hx.2 hy0.le)
    by_cases ha : 0 ≤ a.hi
    · rw [if_pos ha]
      exact div_le_div_of_nonneg_left ha hb hy.1
    · rw [if_neg ha, div_le_div_iff₀ hy0 hbhi]
      exact mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge ha)

/-- Integer grid endpoints, interpreted with an explicit positive scale. -/
structure GridInterval where
  lo : ℤ
  hi : ℤ

namespace GridInterval

def real (s : ℤ) (a : GridInterval) : Interval := ⟨(a.lo : ℝ) / s, (a.hi : ℝ) / s⟩

end GridInterval

def GridEncloses (s : ℤ) (a : GridInterval) (x : ℝ) : Prop := Encloses (a.real s) x

/-- Mathematical floor rounding to the grid `1 / s`. -/
def roundDown (s : ℤ) (x : ℝ) : ℤ := ⌊x * (s : ℝ)⌋
/-- Mathematical ceiling rounding to the grid `1 / s`. -/
def roundUp (s : ℤ) (x : ℝ) : ℤ := ⌈x * (s : ℝ)⌉

def roundOut (s : ℤ) (a : Interval) : GridInterval :=
  ⟨roundDown s a.lo, roundUp s a.hi⟩

theorem roundDown_le (s : ℤ) (hs : 0 < s) (x : ℝ) :
    (roundDown s x : ℝ) / (s : ℝ) ≤ x := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  exact (div_le_iff₀ hsR).2 (Int.floor_le _)

theorem le_roundUp (s : ℤ) (hs : 0 < s) (x : ℝ) :
    x ≤ (roundUp s x : ℝ) / (s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  exact (le_div_iff₀ hsR).2 (Int.le_ceil _)

theorem roundOut_encloses {s : ℤ} (hs : 0 < s) {a : Interval} {x : ℝ}
    (hx : Encloses a x) : GridEncloses s (roundOut s a) x :=
  ⟨(roundDown_le s hs a.lo).trans hx.1, hx.2.trans (le_roundUp s hs a.hi)⟩

/-- The exact integer expression used by Python's `ceil_div`, with Lean integer division. -/
def ceilDiv (n d : ℤ) : ℤ := -((-n) / d)

/-- Directed floor division: valid for every signed numerator and positive denominator. -/
theorem int_div_le_real (n : ℤ) {d : ℤ} (hd : 0 < d) :
    ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply (le_div_iff₀ hdR).2
  exact_mod_cast Int.ediv_mul_le n (ne_of_gt hd)

/-- Directed ceiling division: the negated-floor formula rounds outwards. -/
theorem real_le_ceilDiv (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (n : ℝ) / d ≤ (ceilDiv n d : ℝ) := by
  have h := neg_le_neg (int_div_le_real (-n) hd)
  simpa only [ceilDiv, Int.cast_neg, neg_div, neg_neg] using h


/-- Positive-divisor Lean integer division is exactly the real mathematical floor. -/
theorem int_div_eq_floor (n : ℤ) {d : ℤ} (hd : 0 < d) :
    n / d = ⌊(n : ℝ) / (d : ℝ)⌋ := by
  symm
  apply Int.floor_eq_iff.mpr
  refine ⟨int_div_le_real n hd, ?_⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_lt_iff₀ hdR).2
  have h : (n : ℝ) - (d : ℝ) < ((n / d : ℤ) : ℝ) * (d : ℝ) := by
    exact_mod_cast Int.lt_ediv_mul n hd
  nlinarith

/-- The negated integer quotient is exactly the real mathematical ceiling. -/
theorem ceilDiv_eq_ceil (n : ℤ) {d : ℤ} (hd : 0 < d) :
    ceilDiv n d = ⌈(n : ℝ) / (d : ℝ)⌉ := by
  rw [ceilDiv, int_div_eq_floor (-n) hd, Int.cast_neg, neg_div, Int.floor_neg, neg_neg]

/-- Rounding down loses strictly less than one grid step. -/
theorem roundDown_error_lt_step (s : ℤ) (hs : 0 < s) (x : ℝ) :
    x < (roundDown s x : ℝ) / (s : ℝ) + 1 / (s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [← add_div]
  exact (lt_div_iff₀ hsR).2 (Int.lt_floor_add_one _)

/-- Rounding up adds strictly less than one grid step. -/
theorem roundUp_error_lt_step (s : ℤ) (hs : 0 < s) (x : ℝ) :
    (roundUp s x : ℝ) / (s : ℝ) < x + 1 / (s : ℝ) := by
  have h := roundDown_error_lt_step s hs (-x)
  simp only [roundDown, neg_mul, Int.floor_neg, Int.cast_neg, neg_div] at h
  change (⌈x * (s : ℝ)⌉ : ℝ) / (s : ℝ) < x + 1 / (s : ℝ)
  linarith

/-- A division-free characterization of grid enclosure for a positive scale. -/
theorem grid_encloses_iff {s : ℤ} (hs : 0 < s) (a : GridInterval) (x : ℝ) :
    GridEncloses s a x ↔ (a.lo : ℝ) ≤ x * (s : ℝ) ∧ x * (s : ℝ) ≤ (a.hi : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  change (a.lo : ℝ) / (s : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ) / (s : ℝ) ↔ _
  rw [div_le_iff₀ hsR, le_div_iff₀ hsR]

namespace GridInterval

/-- Integer formulas corresponding to `Interval.of` for a rational `n / d`. -/
def ofRatio (s n d : ℤ) : GridInterval := ⟨n * s / d, ceilDiv (n * s) d⟩
def add (a b : GridInterval) : GridInterval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : GridInterval) : GridInterval := ⟨-a.hi, -a.lo⟩
def sub (a b : GridInterval) : GridInterval := add a (neg b)
def positive (a : GridInterval) : GridInterval := ⟨max 0 a.lo, max 0 a.hi⟩
/-- Both floor and ceiling happen *after* selecting the four integer corners. -/
def mul (s : ℤ) (a b : GridInterval) : GridInterval :=
  ⟨min4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) / s,
   ceilDiv (max4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)) s⟩
/-- The source's positive-denominator division, including negative numerator branches. -/
def div (s : ℤ) (a b : GridInterval) : GridInterval :=
  ⟨a.lo * s / (if 0 ≤ a.lo then b.hi else b.lo),
   ceilDiv (a.hi * s) (if 0 ≤ a.hi then b.lo else b.hi)⟩

end GridInterval

/-- Rational-to-grid conversion encloses the exact rational value (no Python coercion claim). -/
theorem grid_ofRatio_encloses {s d : ℤ} (hs : 0 < s) (hd : 0 < d) (n : ℤ) :
    GridEncloses s (GridInterval.ofRatio s n d) ((n : ℝ) / (d : ℝ)) := by
  apply (grid_encloses_iff hs _ _).2
  constructor
  · change ((n * s / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) * (s : ℝ)
    calc
      _ ≤ ((n * s : ℤ) : ℝ) / (d : ℝ) := int_div_le_real (n * s) hd
      _ = _ := by rw [Int.cast_mul]; ring
  · change (n : ℝ) / (d : ℝ) * (s : ℝ) ≤ (ceilDiv (n * s) d : ℝ)
    calc
      _ = ((n * s : ℤ) : ℝ) / (d : ℝ) := by rw [Int.cast_mul]; ring
      _ ≤ _ := real_le_ceilDiv (n * s) hd

theorem grid_add_encloses {s : ℤ} (hs : 0 < s) {a b : GridInterval} {x y : ℝ}
    (hx : GridEncloses s a x) (hy : GridEncloses s b y) :
    GridEncloses s (a.add b) (x + y) := by
  have hx' := (grid_encloses_iff hs a x).1 hx
  have hy' := (grid_encloses_iff hs b y).1 hy
  apply (grid_encloses_iff hs _ _).2
  constructor
  · simpa only [GridInterval.add, Int.cast_add, add_mul] using add_le_add hx'.1 hy'.1
  · simpa only [GridInterval.add, Int.cast_add, add_mul] using add_le_add hx'.2 hy'.2

theorem grid_neg_encloses {s : ℤ} (hs : 0 < s) {a : GridInterval} {x : ℝ}
    (hx : GridEncloses s a x) : GridEncloses s a.neg (-x) := by
  have hx' := (grid_encloses_iff hs a x).1 hx
  apply (grid_encloses_iff hs _ _).2
  constructor
  · simpa only [GridInterval.neg, Int.cast_neg, neg_mul] using neg_le_neg hx'.2
  · simpa only [GridInterval.neg, Int.cast_neg, neg_mul] using neg_le_neg hx'.1

theorem grid_sub_encloses {s : ℤ} (hs : 0 < s) {a b : GridInterval} {x y : ℝ}
    (hx : GridEncloses s a x) (hy : GridEncloses s b y) :
    GridEncloses s (a.sub b) (x - y) := by
  simpa only [GridInterval.sub, sub_eq_add_neg] using
    grid_add_encloses hs hx (grid_neg_encloses hs hy)

theorem grid_positive_encloses {s : ℤ} (hs : 0 < s) {a : GridInterval} {x : ℝ}
    (hx : GridEncloses s a x) : GridEncloses s a.positive (max 0 x) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hmax (z : ℤ) : ((max 0 z : ℤ) : ℝ) / (s : ℝ) = max 0 ((z : ℝ) / (s : ℝ)) := by
    rw [Int.cast_max, Int.cast_zero, ← max_div_div_right hsR.le, zero_div]
  change ((max 0 a.lo : ℤ) : ℝ) / (s : ℝ) ≤ max 0 x ∧
    max 0 x ≤ ((max 0 a.hi : ℤ) : ℝ) / (s : ℝ)
  rw [hmax, hmax]
  exact positive_encloses hx

theorem grid_positive_encloses_of_nonneg {s : ℤ} (hs : 0 < s)
    {a : GridInterval} {x : ℝ} (hx : GridEncloses s a x) (h0 : 0 ≤ x) :
    GridEncloses s a.positive x := by
  simpa only [max_eq_right h0] using grid_positive_encloses hs hx

/-- Exact source-shaped integer multiplication, including directed rescaling. -/
theorem grid_mul_encloses {s : ℤ} (hs : 0 < s) {a b : GridInterval} {x y : ℝ}
    (hx : GridEncloses s a x) (hy : GridEncloses s b y) :
    GridEncloses s (GridInterval.mul s a b) (x * y) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hx' := (grid_encloses_iff hs a x).1 hx
  have hy' := (grid_encloses_iff hs b y).1 hy
  let L := min4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)
  let U := max4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)
  have hp : (L : ℝ) ≤ (x * (s : ℝ)) * (y * (s : ℝ)) ∧
      (x * (s : ℝ)) * (y * (s : ℝ)) ≤ (U : ℝ) := by
    simpa only [L, U, Encloses, Interval.mul, min4, max4, Int.cast_min,
      Int.cast_max, Int.cast_mul] using
      (mul_encloses (a := ⟨a.lo, a.hi⟩) (b := ⟨b.lo, b.hi⟩) hx' hy')
  apply (grid_encloses_iff hs _ _).2
  constructor
  · change ((L / s : ℤ) : ℝ) ≤ x * y * (s : ℝ)
    apply (int_div_le_real L hs).trans
    apply (div_le_iff₀ hsR).2
    nlinarith [hp.1]
  · change x * y * (s : ℝ) ≤ (ceilDiv U s : ℝ)
    apply le_trans _ (real_le_ceilDiv U hs)
    apply (le_div_iff₀ hsR).2
    nlinarith [hp.2]

/-- Exact source-shaped integer division for a strictly positive denominator interval. -/
theorem grid_div_encloses {s : ℤ} (hs : 0 < s) {a b : GridInterval} {x y : ℝ}
    (hx : GridEncloses s a x) (hy : GridEncloses s b y) (hb : 0 < b.lo) :
    GridEncloses s (GridInterval.div s a b) (x / y) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hx' := (grid_encloses_iff hs a x).1 hx
  have hy' := (grid_encloses_iff hs b y).1 hy
  have hbR : (0 : ℝ) < b.lo := by exact_mod_cast hb
  have hordered : b.lo ≤ b.hi := by exact_mod_cast hy'.1.trans hy'.2
  have hbhi : 0 < b.hi := hb.trans_le hordered
  let dl : ℤ := if 0 ≤ a.lo then b.hi else b.lo
  let du : ℤ := if 0 ≤ a.hi then b.lo else b.hi
  have hdl : 0 < dl := by dsimp [dl]; split <;> assumption
  have hdu : 0 < du := by dsimp [du]; split <;> assumption
  have hcancel : (x * (s : ℝ)) / (y * (s : ℝ)) = x / y :=
    mul_div_mul_right _ _ (ne_of_gt hsR)
  have hdiv : (a.lo : ℝ) / (dl : ℝ) ≤ x / y ∧ x / y ≤ (a.hi : ℝ) / (du : ℝ) := by
    simpa [Encloses, Interval.div, dl, du, hcancel] using
      (div_encloses (a := ⟨a.lo, a.hi⟩) (b := ⟨b.lo, b.hi⟩) hx' hy' hbR)
  apply (grid_encloses_iff hs _ _).2
  constructor
  · change ((a.lo * s / dl : ℤ) : ℝ) ≤ x / y * (s : ℝ)
    calc
      _ ≤ ((a.lo * s : ℤ) : ℝ) / (dl : ℝ) := int_div_le_real (a.lo * s) hdl
      _ = (a.lo : ℝ) / (dl : ℝ) * (s : ℝ) := by rw [Int.cast_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdiv.1 hsR.le
  · change x / y * (s : ℝ) ≤ (ceilDiv (a.hi * s) du : ℝ)
    calc
      _ ≤ (a.hi : ℝ) / (du : ℝ) * (s : ℝ) := mul_le_mul_of_nonneg_right hdiv.2 hsR.le
      _ = ((a.hi * s : ℤ) : ℝ) / (du : ℝ) := by rw [Int.cast_mul]; ring
      _ ≤ _ := real_le_ceilDiv (a.hi * s) hdu

/-- An integer lower endpoint greater than zero certifies real positivity at any positive scale. -/
theorem grid_pos_of_lower_pos {s : ℤ} (hs : 0 < s) {a : GridInterval} {x : ℝ}
    (hx : GridEncloses s a x) (hlo : 0 < a.lo) : 0 < x := by
  apply pos_of_lower_pos hx
  change (0 : ℝ) < (a.lo : ℝ) / (s : ℝ)
  exact div_pos (by exact_mod_cast hlo) (by exact_mod_cast hs)

/-- The source's fixed scale, without hard-coding it in the general contracts. -/
def verifierScale : ℤ := 10 ^ 28

theorem verifierScale_pos : 0 < verifierScale := by norm_num [verifierScale]

end
end Section4.IntervalArithmetic
