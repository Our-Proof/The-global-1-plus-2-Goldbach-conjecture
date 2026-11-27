import ChenSections.LowerOrdinaryProof
import Mathlib.Algebra.GCDMonoid.Finset

/-! The second-order ordinary upper sieve, applied directly to the actual
quadratic Mangoldt progression. -/

namespace ChenSections.LowerOrdinaryProof

open scoped BigOperators Classical
noncomputable section

theorem bonferroni_divisor_indicator (U : Finset ℕ) (m : ℕ) :
    (if ∀ p ∈ U, ¬p ∣ m then (1 : ℝ) else 0) ≤
      1 - (∑ p ∈ U, if p ∣ m then (1 : ℝ) else 0) +
      ∑ S ∈ U.powersetCard 2, if ∀ p ∈ S, p ∣ m then (1 : ℝ) else 0 := by
  classical
  let factors := U.filter (fun p => p ∣ m)
  have heq : (U.powersetCard 2).filter (fun S => ∀ p ∈ S, p ∣ m) =
      factors.powersetCard 2 := by
    ext S
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub,hcard⟩,hd⟩
      exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hsub hp,hd p hp⟩,hcard⟩
    · rintro ⟨hsub,hcard⟩
      exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1,hcard⟩,
        fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
  rw [← Finset.sum_filter, ← Finset.sum_filter, heq]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
  have hzero : factors.card = 0 ↔ ∀ p ∈ U, ¬p ∣ m := by
    rw [Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff
  by_cases hz : factors.card = 0
  · rw [ite_eq_left (hzero.mp hz)]
    change (1 : ℝ) ≤ 1 - (factors.card : ℝ) + (factors.card.choose 2 : ℝ)
    simp [hz]
  · rw [ite_eq_right (mt hzero.mpr hz)]
    have h := LowerOrdinary.second_order_bonferroni factors.card
    rw [ite_eq_right hz] at h
    exact_mod_cast h

def headInputs (N d : ℕ) (H : Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => n.Coprime N ∧ d ∣ N-n ∧ ∀ p ∈ H, ¬p ∣ N-n)

def headProgression (N d : ℕ) (H : Finset ℕ) : ℝ :=
  ∑ n ∈ headInputs N d H, mangoldtWeight N n

private theorem head_extra_progression (N d : ℕ) (H S : Finset ℕ) :
    (∑ n ∈ headInputs N d H, if ∀ p ∈ S, p ∣ N-n then mangoldtWeight N n else 0) =
      headProgression N (lcm d (S.lcm id)) H := by
  rw [← Finset.sum_filter]
  unfold headProgression
  congr 1
  ext n
  simp only [headInputs, Finset.mem_filter, lcm_dvd_iff, Finset.lcm_dvd_iff, id_eq]
  tauto

/-- Complete exclusion on H and quadratic Bonferroni on U, where H and U
can be chosen independently for each row. -/
theorem actual_progression_bonferroni (N d : ℕ) (H U : Finset ℕ)
    (hH : H ⊆ LowerOrdinary.firstCellSievePrimes N) (hU : U ⊆ LowerOrdinary.firstCellSievePrimes N) :
    siftedProgression N d ≤ headProgression N d H -
      (∑ p ∈ U, headProgression N (lcm d p) H) +
      ∑ S ∈ U.powersetCard 2, headProgression N (lcm d (S.lcm id)) H := by
  classical
  have hs : (headInputs N d H).filter (fun n => n ∈ rawSurvivors N) =
      (rawSurvivors N).filter (fun n => d ∣ N-n) := by
    ext n
    constructor
    · intro h
      obtain ⟨hh,hr⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hr,(Finset.mem_filter.mp hh).2.2.1⟩
    · intro h
      obtain ⟨hr,hd⟩ := Finset.mem_filter.mp h
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      obtain ⟨hc,hp⟩ := (mem_rawSurvivors_iff N n hlt).mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hlt,hc,hd,fun p hp' => hp p (hH hp')⟩,hr⟩
  have hraw : siftedProgression N d = ∑ n ∈ headInputs N d H,
      if n ∈ rawSurvivors N then mangoldtWeight N n else 0 := by
    unfold siftedProgression
    rw [← Finset.sum_filter, ← Finset.sum_filter, hs]
  have hpoint (n : ℕ) (hn : n ∈ headInputs N d H) :
      (if n ∈ rawSurvivors N then mangoldtWeight N n else 0) ≤
        mangoldtWeight N n -
        (∑ p ∈ U, if p ∣ N-n then mangoldtWeight N n else 0) +
        ∑ S ∈ U.powersetCard 2, if ∀ p ∈ S, p ∣ N-n then mangoldtWeight N n else 0 := by
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hnon := mangoldtWeight_nonneg hlt
    have hb := mul_le_mul_of_nonneg_left (bonferroni_divisor_indicator U (N-n)) hnon
    simp only [mul_add, mul_sub, mul_one, Finset.mul_sum, mul_ite, mul_zero] at hb
    apply le_trans _ hb
    by_cases hr : n ∈ rawSurvivors N
    · have hsmall := ((mem_rawSurvivors_iff N n hlt).mp hr).2
      simp only [ite_eq_left hr, ite_eq_left (show ∀ p ∈ U, ¬p ∣ N-n from fun p hp => hsmall p (hU hp))]
      exact le_rfl
    · rw [ite_eq_right hr]
      split <;> positivity
  have hsum := Finset.sum_le_sum hpoint
  rw [hraw]
  apply hsum.trans_eq
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := headInputs N d H) (t := U),
    Finset.sum_comm (s := headInputs N d H) (t := U.powersetCard 2)]
  have hsingle (p : ℕ) : (∑ n ∈ headInputs N d H, if p ∣ N-n then mangoldtWeight N n else 0) =
      headProgression N (lcm d p) H := by
    simpa using head_extra_progression N d H {p}
  simp only [hsingle, head_extra_progression, headProgression]

end
end ChenSections.LowerOrdinaryProof
