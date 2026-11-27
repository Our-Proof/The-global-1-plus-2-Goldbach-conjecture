import ChenSections.LowerSwitchedProofDeletion

/-! Identification of the retained arithmetic sieve coefficients in the
prime-deletion inequality. -/

namespace ChenSections.LowerSwitchedProofSignedMasks

open LowerSwitchedProof LowerSwitchedProofCharacters LowerSwitchedProofProjection
open LowerSwitchedProofConductors LowerSwitchedProofDeletion
open scoped Classical BigOperators
noncomputable section

theorem intersect_pieces {h t H T : Finset ℕ} (hh : h ⊆ H) (ht : t ⊆ T)
    (hd : Disjoint H T) : (h ∪ t) ∩ H = h ∧ (h ∪ t) ∩ T = t := by
  constructor <;> ext p <;> simp only [Finset.mem_inter,Finset.mem_union]
  · exact ⟨fun h' => h'.1.elim id (fun ht' => False.elim (Finset.disjoint_left.mp hd h'.2 (ht ht'))),
      fun hp => ⟨Or.inl hp,hh hp⟩⟩
  · exact ⟨fun h' => h'.1.elim (fun hh' => False.elim (Finset.disjoint_left.mp hd (hh hh') h'.2)) id,
      fun hp => ⟨Or.inr hp,ht hp⟩⟩

private theorem powerset_union_sum (H T : Finset ℕ) (hd : Disjoint H T) (F : Finset ℕ → ℂ) :
    (∑ s ∈ (H ∪ T).powerset, F s) = ∑ h ∈ H.powerset, ∑ t ∈ T.powerset, F (h ∪ t) := by
  suffices he : (∑ a ∈ H.powerset ×ˢ T.powerset, F (a.1 ∪ a.2)) =
      ∑ s ∈ (H ∪ T).powerset, F s by
    simpa only [Finset.sum_product] using he.symm
  apply Finset.sum_bij (fun ht _ => ht.1 ∪ ht.2)
  · intro a ha
    obtain ⟨hh,ht⟩ := Finset.mem_product.mp ha
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp hh) (Finset.mem_powerset.mp ht))
  · intro a ha b hb hab
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_product.mp hb
    have hA := intersect_pieces (Finset.mem_powerset.mp ha₁) (Finset.mem_powerset.mp ha₂) hd
    have hB := intersect_pieces (Finset.mem_powerset.mp hb₁) (Finset.mem_powerset.mp hb₂) hd
    exact Prod.ext (hA.1.symm.trans ((congrArg (· ∩ H) hab).trans hB.1))
      (hA.2.symm.trans ((congrArg (· ∩ T) hab).trans hB.2))
  · intro s hs
    refine ⟨(s∩H,s∩T),Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩,?_⟩
    have hh := Finset.mem_powerset.mp hs
    ext p
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · rintro (⟨hs,_⟩ | ⟨hs,_⟩) <;> exact hs
    · intro hp
      exact (Finset.mem_union.mp (hh hp)).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)
  · intro _ _; rfl

private theorem one_card (T : Finset ℕ) : T.powersetCard 1 = T.image (fun p => {p}) := by
  ext s
  constructor
  · intro hs
    obtain ⟨h,ht⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp ht
    exact Finset.mem_image.mpr ⟨p,h (Finset.mem_singleton_self _),rfl⟩
  · intro hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    simp [hp]

private theorem tail_sum (T : Finset ℕ) (F : Finset ℕ → ℂ) :
    (∑ t ∈ T.powerset, if t.card ≤ 2 then (-1:ℂ)^t.card * F t else 0) =
      F ∅ - (∑ p ∈ T, F {p}) + ∑ t ∈ T.powersetCard 2, F t := by
  have h (t : Finset ℕ) :
      (if t.card ≤ 2 then (-1:ℂ)^t.card * F t else 0) =
       (if t.card=0 then F t else 0) - (if t.card=1 then F t else 0) + (if t.card=2 then F t else 0) := by
    by_cases h₀ : t.card=0
    · simp [h₀]
    by_cases h₁ : t.card=1
    · simp [h₁]
    by_cases h₂ : t.card=2
    · simp [h₂]
    · simp [h₀,h₁,h₂,show ¬t.card ≤ 2 by omega]
  have hf (k) : T.powerset.filter (fun s => s.card=k) = T.powersetCard k := by ext s; simp
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.sum_filter,
    ←Finset.sum_filter,hf,hf,hf,one_card,Finset.sum_image]
  · simp
  · intro a _ b _ hab
    simpa using hab

theorem signedSieve_all (N : ℕ) (F : Finset ℕ → ℂ) :
    signedSieve N F = ∑ d ∈ (sievePrimes N).powerset,
      if (d ∩ tailPrimes).card ≤ 2 then (-1:ℂ)^d.card * F d else 0 := by
  let H := retained headPrimes N
  let T := retained tailPrimes N
  have h₀ : Disjoint headPrimes tailPrimes := by decide +kernel
  have hd : Disjoint H T := h₀.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [show sievePrimes N = H ∪ T by rfl,powerset_union_sum H T hd]
  unfold signedSieve
  apply Finset.sum_congr rfl
  intro h hh
  have hs := Finset.mem_powerset.mp hh
  have hinner (t : Finset ℕ) (ht : t ∈ T.powerset) :
      (if ((h ∪ t) ∩ tailPrimes).card ≤ 2 then (-1:ℂ)^(h ∪ t).card * F (h ∪ t) else 0) =
        (-1:ℂ)^h.card * (if t.card ≤ 2 then (-1:ℂ)^t.card * F (h ∪ t) else 0) := by
    have hsub := Finset.mem_powerset.mp ht
    have hy := (intersect_pieces (hs.trans (Finset.filter_subset _ _))
      (hsub.trans (Finset.filter_subset _ _)) h₀).2
    rw [hy,Finset.card_union_of_disjoint (hd.mono hs hsub),pow_add,mul_ite,mul_zero,mul_assoc]
  rw [Finset.sum_congr rfl hinner,←Finset.mul_sum,tail_sum]
  simp [Finset.union_singleton,T]

def signedModulus (d : Finset ℕ) : ℝ :=
  if (d ∩ tailPrimes).card ≤ 2 then (-1:ℝ)^d.card/((modulus d).totient:ℝ) else 0

theorem actual_coefficient (N : ℕ) (f : Finset ℕ) :
    conductorCoefficient N f = (upperCoefficient signedModulus (sievePrimes N) f:ℂ) := by
  unfold conductorCoefficient upperCoefficient
  rw [signedSieve_all,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : (d ∩ tailPrimes).card ≤ 2 <;> by_cases hs : f ⊆ d <;>
    simp [signedModulus,h,hs,div_eq_mul_inv]

end
end ChenSections.LowerSwitchedProofSignedMasks
