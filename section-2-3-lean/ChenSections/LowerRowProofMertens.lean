import ChenSections.LowerRowProofMertensBase
import ChenSections.LowerRowProofMertensNumbers
namespace ChenSections.LowerRowProof
open Real Finset MertensCert
noncomputable section

private theorem units_le (p : ℕ) (hp : p.Prime) :
    (units p : ℝ)/scale ≤ primeLoss p := by
  have h₁ : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h₀ : 0 < (p:ℝ) := by positivity
  have hx : |1/(p:ℝ)| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact (div_lt_one h₀).mpr h₁
  have hash := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hlog := hash.summable.sum_le_tsum (range 18) (by intros; positivity)
  rw [hash.tsum_eq] at hlog
  rw [show 18=17+1 by decide,Finset.sum_range_succ'] at hlog
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_add,pow_one,div_one] at hlog
  unfold units primeLoss
  rw [if_pos hp,Nat.cast_sum,Finset.sum_div]
  apply le_trans (Finset.sum_le_sum (g := fun k : ℕ => (1/(p:ℝ))^(k+1+1)/((k:ℝ)+1+1)) ?_)
  · linarith only [hlog]
  intro k _
  have hcast := (Nat.cast_div_le (m := scale) (n := (k+2)*p^(k+2)) (α := ℝ))
  have hs : (0:ℝ) < scale := by norm_num [scale]
  apply (div_le_iff₀ hs).2
  convert hcast using 1
  push_cast
  simp only [div_pow,one_pow,div_div]
  field_simp
  ring

theorem meisselMertensConstant_certified : meisselMertensConstant < 0.261538922361 := by
  have hinf := loss_summable.sum_le_tsum trialPrimes (fun p _ => (loss_bounds p).1)
  have hsum : (∑ p ∈ trialPrimes, units p : ℕ)/ (scale:ℝ) ≤ ∑ p ∈ trialPrimes, primeLoss p := by
    rw [Nat.cast_sum,Finset.sum_div]
    exact Finset.sum_le_sum (fun p hp => units_le p (mem_filter.mp hp).2)
  rw [prime_loss_check] at hsum
  have heq : (fun p : ℕ => if p.Prime then log (1-1/(p:ℝ)) + 1/p else 0) =
      fun p => -primeLoss p := by
    funext p
    by_cases h : p.Prime <;> simp [primeLoss,h] <;> ring
  unfold meisselMertensConstant
  rw [heq,tsum_neg]
  norm_num [scale] at hsum
  linarith [EulerGamma.gamma_bounds.2]

theorem meisselMertensConstant_lt : meisselMertensConstant < 0.26157 :=
  meisselMertensConstant_certified.trans (by norm_num)

end
end ChenSections.LowerRowProof
