import ChenSections.SharedWindowsPowerSquares
import ChenSections.SharedWindowsPowerCountCore

namespace ChenSections.LongWindowsPower
open Real Finset
noncomputable section

theorem power_size {n : ℕ} (hn : 0<n) (hl : 15.0875 ≤ log n) (hu : log n ≤ 24.85) :
    1600 ≤ sqrt n ∧ n < 2^36 := by
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hexp : exp (log n/2) = sqrt n := by rw [sqrt_eq_rpow,rpow_def_of_pos h₀]; congr 1; ring
  have hs := exp_window_floor.trans (exp_le_exp.mpr (show 15.0875/2≤log n/2 by linarith))
  rw [hexp] at hs
  have hlog : 24.85 < log ((2:ℝ)^36) := by rw [log_pow]; norm_num; linarith [log_two_gt_d9]
  have hnum := (log_lt_log_iff h₀ (by positivity : 0<(2:ℝ)^36)).mp (hu.trans_lt hlog)
  exact ⟨by linarith,by exact_mod_cast hnum⟩

private theorem power_base {p k j b : ℕ} (hp : 2≤p) (hj : j≤k) (hb : 36≤b*j) (h : p^k < 2^36) :
    p ≤ 2^b := by
  by_contra! hn
  have h₁ : 2^36 ≤ (2^b)^j := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) hb
  have h₂ : (2^b)^j ≤ p^j := Nat.pow_le_pow_left hn.le _
  have h₃ : p^j ≤ p^k := Nat.pow_le_pow_right (by omega) hj
  omega

theorem higher_support {p k : ℕ} (hp : p.Prime) (hk : 3≤k) (h : p^k < 2^36) :
    k≤35 ∧ (k=3 → p ∈ primeBases 4096) ∧ (4≤k → p ∈ primeBases 512) ∧
      (6≤k → p ∈ primeBases 64) := by
  have h36 : k < 36 := by
    by_contra! hk'
    have h₁ : 2^36 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk'
    have h₂ : 2^k ≤ p^k := Nat.pow_le_pow_left hp.two_le _
    omega
  have base {b : ℕ} (hpb : p ≤ b) : p ∈ primeBases b := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  exact ⟨by omega,fun _ => base (power_base (b:=12) hp.two_le hk (by decide) h),
    fun h4 => base (power_base (b:=9) hp.two_le h4 (by decide) h),
    fun h6 => base (power_base (b:=6) hp.two_le h6 (by decide) h)⟩

end
end ChenSections.LongWindowsPower
