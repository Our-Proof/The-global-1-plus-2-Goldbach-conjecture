import ChenSections.SharedWindowsPowerSquareData
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace ChenSections.LongWindowsPower
open Real Finset WindowSieve
noncomputable section

def squareBases (upper : ℕ) := (Ico 1843 upper).filter Nat.Prime

private theorem square_mass {upper B : ℕ} (hB : mass 1843 upper ≤ B) :
    (∑ p ∈ squareBases upper, 1/(2*(p:ℝ))) ≤ (B:ℝ)/(2*10^12) := by
  have hr (p : ℕ) (hp : p.Prime) : 10^12*(1/(p:ℝ)) ≤ (rounded p:ℝ) := by
    have h := Nat.mod_add_div (10^12+p-1) p
    have h' := Nat.mod_lt (10^12+p-1) hp.pos
    have hb : 10^12 ≤ rounded p*p := by unfold rounded; rw [mul_comm]; omega
    rw [mul_one_div]
    exact (div_le_iff₀ (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hb)
  have he : (∑ p ∈ squareBases upper, rounded p) = mass 1843 upper := by
    unfold mass squareBases
    rw [sum_filter]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2*10^12)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ squareBases upper, (rounded p:ℝ) := by
      apply sum_le_sum; intro p hp
      have h := hr p (mem_filter.mp hp).2
      convert h using 1; ring
    _ = ((∑ p ∈ squareBases upper, rounded p):ℕ) := by push_cast; rfl
    _ ≤ _ := by exact_mod_cast he.trans_le hB

theorem square_mass_first : (∑ p ∈ squareBases 266553, 1/(2*(p:ℝ))) ≤ 0.253 :=
  (square_mass squareFirstBudget).trans (by norm_num)

theorem square_mass_second : (∑ p ∈ squareBases 24727, 1/(2*(p:ℝ))) ≤ 0.148 :=
  (square_mass squareSecondBudget).trans (by norm_num)

theorem exp_window_floor : (1850:ℝ) ≤ exp (15.0875/2) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 15.0875/2) 16
  refine le_trans ?_ h
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem square_support {p : ℕ} (hp : p.Prime) (hl : 15.0875 ≤ 2*log p) :
    (2*log p ≤ 24.85 → p ∈ squareBases 266553) ∧
    (2*log p ≤ 19.9125 → p ∈ squareBases 24727) := by
  have h₀ : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hlow : 1843 ≤ p := by
    have h := exp_window_floor.trans (exp_le_exp.mpr (show 15.0875/2 ≤ log p by linarith))
    rw [exp_log h₀] at h
    exact_mod_cast (show (1843:ℝ) ≤ p by linarith)
  have h1 : (12.425:ℝ) < log ((2:ℝ)^18) := by rw [log_pow]; norm_num; linarith [log_two_gt_d9]
  have h3 : (1:ℝ) ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  have h2 : (9.95625:ℝ) < log (3*(2:ℝ)^13) := by
    rw [log_mul (by norm_num) (by positivity), log_pow]; norm_num; linarith [log_two_gt_d9]
  constructor <;> intro h
  · have hh := (log_lt_log_iff h₀ (by positivity : 0<(2:ℝ)^18)).mp
      ((show log p ≤ 12.425 by linarith).trans_lt h1)
    have hpn : p < 2^18 := by exact_mod_cast hh
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hlow,by omega⟩,hp⟩
  · have hh := (log_lt_log_iff h₀ (by positivity : 0<3*(2:ℝ)^13)).mp
      ((show log p ≤ 9.95625 by linarith).trans_lt h2)
    have hpn : p < 3*2^13 := by exact_mod_cast hh
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hlow,by omega⟩,hp⟩

end
end ChenSections.LongWindowsPower
