import ChenSections.SharedWindowsPowerSquares
import ChenSections.SharedWindowsPowerCounts

namespace ChenSections.LongWindowsPower
open Real Finset
noncomputable section

def candidates (upper : ℕ) : Finset (ℕ × ℕ) :=
  ((squareBases upper ×ˢ {2}) ∪ (primeBases 4096 ×ˢ {3})) ∪
    (primeBases 512 ×ˢ Icc 4 5) ∪ (primeBases 64 ×ˢ Icc 6 35)

def fee (a : ℕ × ℕ) : ℝ :=
  if a.2=2 then 1/(2*(a.1:ℝ)) else if a.2=3 then 1/(3*1600) else
    if a.2≤5 then 1/(4*1600) else 1/(6*1600)

theorem fee_nonneg (a : ℕ×ℕ) : 0 ≤ fee a := by
  unfold fee; split_ifs <;> positivity

private theorem union_bound {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (h : ∀ x, 0≤f x) : ∑x∈s∪t, f x ≤ ∑x∈s, f x + ∑x∈t, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [insert_union,sum_insert ha]
    by_cases hh : a ∈ s∪t
    · rw [insert_eq_of_mem hh]; linarith [h a]
    · rw [sum_insert hh]; linarith

private theorem constant_cost (s t : Finset ℕ) (b : ℝ)
    (h : ∀ p ∈ s, ∀ k ∈ t, fee (p,k) = b) :
    ∑a ∈ s ×ˢ t, fee a = (s.card:ℝ)*(t.card:ℝ)*b := by
  calc
    _ = ∑ _a ∈ s ×ˢ t, b := by
      apply sum_congr rfl; intro a ha
      exact h _ (mem_product.mp ha).1 _ (mem_product.mp ha).2
    _ = _ := by simp [card_product,nsmul_eq_mul,mul_assoc]

theorem candidates_cost (upper : ℕ) :
    ∑ a ∈ candidates upper, fee a ≤ (∑p ∈ squareBases upper, 1/(2*(p:ℝ))) + 0.2125 := by
  let s := squareBases upper ×ˢ ({2}:Finset ℕ)
  let t := primeBases 4096 ×ˢ ({3}:Finset ℕ)
  let u := primeBases 512 ×ˢ Icc 4 5
  let w := primeBases 64 ×ˢ Icc 6 35
  have hs : ∑a∈s, fee a = ∑p∈squareBases upper,1/(2*(p:ℝ)) := by
    simp [s,fee]
  have ht : ∑a∈t, fee a ≤ 570/(3*1600) := by
    rw [show ∑a∈t, fee a = _ from constant_cost _ _ (1/(3*1600))
      (by intro p hp k hk; simp only [mem_singleton] at hk; subst k; norm_num [fee])]
    simp only [card_singleton,Nat.cast_one,mul_one]
    have h : ((primeBases 4096).card:ℝ) ≤ 570 := by exact_mod_cast primes_le_4096
    linarith
  have hu : ∑a∈u, fee a ≤ 2*100/(4*1600) := by
    rw [show ∑a∈u, fee a = _ from constant_cost _ _ (1/(4*1600))
      (by intro p hp k hk; obtain ⟨hl,hh⟩ := mem_Icc.mp hk
          simp [fee,show k≠2 by omega,show k≠3 by omega,hh])]
    have h : ((primeBases 512).card:ℝ) ≤ 100 := by exact_mod_cast primes_le_512
    rw [show (Icc 4 5 : Finset ℕ).card = 2 by decide]
    push_cast; linarith
  have hw : ∑a∈w, fee a ≤ 30*20/(6*1600) := by
    rw [show ∑a∈w, fee a = _ from constant_cost _ _ (1/(6*1600))
      (by intro p hp k hk; obtain ⟨hl,hh⟩ := mem_Icc.mp hk
          simp [fee,show k≠2 by omega,show k≠3 by omega,show ¬k≤5 by omega])]
    have h : ((primeBases 64).card:ℝ) ≤ 20 := by exact_mod_cast primes_le_64
    rw [show (Icc 6 35 : Finset ℕ).card = 30 by decide]
    push_cast; linarith
  change ∑a∈((s∪t)∪u)∪w, fee a ≤ _
  linarith [union_bound ((s∪t)∪u) w fee fee_nonneg,
    union_bound (s∪t) u fee fee_nonneg,union_bound s t fee fee_nonneg]

end
end ChenSections.LongWindowsPower
