import ChenSections.LowerSwitchedProofSignedMasks
import ChenSections.LowerConductor

/-! The actual conductor moments of an arbitrary retained sieve, bounded
by the six fully evaluated moments from the manuscript's table. -/

namespace ChenSections.LowerSwitchedProofFullMoments

open LowerSwitchedProof LowerSwitchedProofProjection LowerSwitchedProofCharacters
open LowerSwitchedProofDeletion LowerSwitchedProofConductors LowerSwitchedProofSignedMasks
open LowerConductor
open scoped Classical BigOperators
noncomputable section

def fullPrimes := headPrimes ∪ tailPrimes

private theorem full_valid (p) (hp : p ∈ fullPrimes) : p.Prime ∧ 3 ≤ p := by
  have h : ∀ q ∈ fullPrimes, Nat.Prime q ∧ 3 ≤ q := by decide +kernel
  exact h p hp

private def activeMasks : Finset (Finset ℕ) :=
  (headPrimes.powerset ×ˢ (tailPrimes.powerset.filter (fun t => t.card ≤ 2))).image
    (fun ht => ht.1 ∪ ht.2)

private theorem active_membership (d : Finset ℕ) :
    d ∈ activeMasks ↔ d ⊆ fullPrimes ∧ (d ∩ tailPrimes).card ≤ 2 := by
  have hd : Disjoint headPrimes tailPrimes := by decide +kernel
  constructor
  · intro h
    obtain ⟨⟨s,t⟩,hmem,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hmem
    obtain ⟨ht,hc⟩ := Finset.mem_filter.mp ht
    have h₁ := Finset.mem_powerset.mp hs
    have h₂ := Finset.mem_powerset.mp ht
    exact ⟨Finset.union_subset_union h₁ h₂,by simpa only [(intersect_pieces h₁ h₂ hd).2] using hc⟩
  · rintro ⟨h,hc⟩
    refine Finset.mem_image.mpr ⟨(d∩headPrimes,d∩tailPrimes),Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,hc⟩⟩,?_⟩
    ext p
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · rintro (⟨hp,_⟩|⟨hp,_⟩) <;> exact hp
    · intro hp
      rcases Finset.mem_union.mp (h hp) with hh | ht
      · exact Or.inl ⟨hp,hh⟩
      · exact Or.inr ⟨hp,ht⟩

private def signedValue (d : Finset ℕ) : ℚ :=
  (-1:ℚ)^d.card/((∏ p ∈ d, (p-1:ℕ):ℕ):ℚ)

private def entry (d : Finset ℕ) : ℕ × ℚ := (modulus d,signedValue d)

private def maskList : List (Finset ℕ) := ∅ :: indexedPrimeConductors.map (fun a => a.2.toFinset)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem mask_moduli_distinct : (maskList.map modulus).Nodup := by decide +kernel

private theorem mask_list_distinct : maskList.Nodup := List.Nodup.of_map _ mask_moduli_distinct

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem mask_list_entries : maskList.map entry = signedModulusTable := by decide +kernel

private theorem list_covers_active : maskList.toFinset = activeMasks := by
  have valid : maskList.all (fun d => decide (d ⊆ fullPrimes ∧ (d ∩ tailPrimes).card ≤ 2)) = true := by
    set_option maxRecDepth 16384 in decide +kernel
  have hs : maskList.toFinset ⊆ activeMasks := by
    intro d hd
    exact (active_membership _).mpr (of_decide_eq_true ((List.all_eq_true.mp valid) _ (List.mem_toFinset.mp hd)))
  apply Finset.eq_of_subset_of_card_le hs
  have hhead : headPrimes.powerset.card = 8 := by decide +kernel
  have htail : (tailPrimes.powerset.filter (fun t => t.card ≤ 2)).card = 79 := by
    set_option maxRecDepth 16384 in decide +kernel
  have hlen : maskList.length = 632 := by decide +kernel
  rw [List.toFinset_card_of_nodup mask_list_distinct,hlen]
  apply Finset.card_image_le.trans
  rw [Finset.card_product,hhead,htail]

private theorem actual_directory : activeMasks.image entry = signedModulusTable.toFinset := by
  rw [←list_covers_active,←mask_list_entries]
  ext a
  simp

private theorem directory_unique : signedModulusTable.Nodup := by
  rw [←mask_list_entries]
  apply List.Nodup.of_map Prod.fst
  rw [List.map_map]
  exact mask_moduli_distinct

private theorem selected_directory :
    (indexedPrimeConductors.map (fun a => a.2.toFinset)).toFinset = activeMasks.erase ∅ := by
  rw [←list_covers_active]
  have hn := (List.nodup_cons.mp mask_list_distinct).1
  simp [maskList,hn]

private theorem selected_unique :
    (indexedPrimeConductors.map (fun a => a.2.toFinset)).Nodup := (List.nodup_cons.mp mask_list_distinct).2

private theorem modulus_factors {d : Finset ℕ} (hd : d ⊆ fullPrimes) :
    (modulus d).primeFactors = d := Nat.primeFactors_prod (fun _ hp => (full_valid _ (hd hp)).1)

private theorem divides_iff_subset {f d : Finset ℕ} (hf : f ⊆ fullPrimes) (hd : d ⊆ fullPrimes) :
    modulus f ∣ modulus d ↔ f ⊆ d := by
  rw [modulus_dvd_iff _ (fun p hp => (full_valid _ (hf hp)).1)]
  constructor
  · intro h p hp
    rw [← modulus_factors hd]
    exact Nat.mem_primeFactors.mpr ⟨(full_valid _ (hf hp)).1,h p hp,
      Finset.prod_ne_zero_iff.mpr (fun q hq => (full_valid _ (hd hq)).1.ne_zero)⟩
  · intro h p hp
    exact Finset.dvd_prod_of_mem id (h hp)

private theorem totient_nat (d : Finset ℕ) (hd : d ⊆ fullPrimes) :
    (modulus d).totient = ∏ p ∈ d, (p-1:ℕ) := by
  induction d using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p d hp ih =>
    have h := (full_valid p (hd (Finset.mem_insert_self _ _))).1
    have hs := fun q (hq : q ∈ d) => hd (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (modulus d) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes h (full_valid _ (hs q hq)).1).mpr (fun he => hp (he ▸ hq))
    rw [show modulus (insert p d)=p*modulus d by simp [modulus,hp],Nat.totient_mul hc,
      Nat.totient_prime h,ih hs,Finset.prod_insert hp]

private theorem lookup_as_list (L : List (ℕ×ℚ)) (f : ℕ) :
    ((L.filter (fun a => a.1 % f == 0)).map Prod.snd).sum =
      (L.map (fun a => if f ∣ a.1 then a.2 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : f ∣ a.1
    · simp [Nat.dvd_iff_mod_eq_zero.mp h,h,ih]
    · have h' : a.1 % f ≠ 0 := fun he => h (Nat.dvd_iff_mod_eq_zero.mpr he)
      simp [List.filter_cons,h,h',ih]

theorem full_coefficient (f : Finset ℕ) (hf : f ⊆ fullPrimes) :
    upperCoefficient signedModulus fullPrimes f = (coefficientAt (modulus f):ℝ) := by
  let G := fun a : ℕ×ℚ => if modulus f ∣ a.1 then a.2 else 0
  have he : coefficientAt (modulus f) = ∑ a ∈ activeMasks.image entry, G a := by
    rw [actual_directory,List.sum_toFinset G directory_unique]
    exact lookup_as_list _ _
  have hinj {x} (hx : x ∈ activeMasks) {y} (hy : y ∈ activeMasks) (h : entry x=entry y) : x=y := by
    have hm := congrArg Prod.fst h
    exact (modulus_factors ((active_membership x).mp hx).1).symm.trans
      ((congrArg Nat.primeFactors hm).trans (modulus_factors ((active_membership y).mp hy).1))
  rw [he,Finset.sum_image (fun _ h _ h' hh => hinj h h' hh),Rat.cast_sum]
  unfold upperCoefficient
  have hsub : activeMasks ⊆ fullPrimes.powerset := fun d hd =>
    Finset.mem_powerset.mpr ((active_membership d).mp hd).1
  calc
    _ = ∑ d ∈ activeMasks, if f ⊆ d then signedModulus d else 0 := by
      symm
      apply Finset.sum_subset_zero_on_sdiff hsub
      · intro d hd
        obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hd
        have hc : ¬(d ∩ tailPrimes).card ≤ 2 := fun hh =>
          hn ((active_membership d).mpr ⟨Finset.mem_powerset.mp h,hh⟩)
        simp [signedModulus,hc]
      · intro _ _; rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨h,hc⟩ := (active_membership d).mp hd
      by_cases hs : f ⊆ d
      · simp [G,entry,signedValue,signedModulus,hs,hc,(divides_iff_subset hf h).mpr hs,totient_nat d h]
      · have hdiv : ¬modulus f ∣ modulus d := fun hh => hs ((divides_iff_subset hf h).mp hh)
        simp [G,entry,hs,hdiv]

private theorem inactive_zero (f : Finset ℕ) (hf : f ⊆ fullPrimes) (h : f ∉ activeMasks) :
    upperCoefficient signedModulus fullPrimes f = 0 := by
  have hc : ¬(f ∩ tailPrimes).card ≤ 2 := fun h' => h ((active_membership f).mpr ⟨hf,h'⟩)
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hs : f ⊆ d
  · have hi : f ∩ tailPrimes ⊆ d ∩ tailPrimes := fun p hp =>
      Finset.mem_inter.mpr ⟨hs (Finset.mem_inter.mp hp).1,(Finset.mem_inter.mp hp).2⟩
    have hcard := Finset.card_le_card hi
    have h' : ¬(d ∩ tailPrimes).card ≤ 2 := fun h'' => hc (hcard.trans h'')
    simp [signedModulus,hs,h']
  · simp [hs]

private theorem normalized_weight (half : Bool) {p : ℕ} (hp : 3 ≤ p) :
    primeCost half p = ((p:ℝ)-2) * (if half then Real.sqrt (localSpacing p) else 1) := by
  have hr : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hn : (p:ℝ)-1 ≠ 0 := by linarith
  unfold primeCost localSurvival
  field_simp
  ring

private theorem weighs_selected (half : Bool) (k : ℕ) (a : ℚ×List ℕ) (ha : a ∈ indexedPrimeConductors) :
    momentWeight half k a.2.toFinset * |upperCoefficient signedModulus fullPrimes a.2.toFinset| =
      |(a.1:ℝ)| *
      (if half then (a.2.map (fun p => Real.sqrt (localSpacing p))).prod else 1) *
      (a.2.map (fun p : ℕ => Real.log (p:ℝ))).sum^k := by
  have hmem : a.2.toFinset ∈ (indexedPrimeConductors.map (fun x => x.2.toFinset)).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [selected_directory] at hmem
  have hd := indexed_primes_nodup a ha
  have hs := ((active_membership _).mp (Finset.mem_erase.mp hmem).2).1
  have he : modulus a.2.toFinset = a.2.prod := by simp [modulus,List.prod_toFinset _ hd]
  have hlog : (∑ p ∈ a.2.toFinset, Real.log (p:ℝ)) = (a.2.map (fun p : ℕ => Real.log (p:ℝ))).sum :=
    List.sum_toFinset _ hd
  have hcoef := coefficientAt_selected a ha
  have hreal : |(coefficientAt a.2.prod:ℝ)| * (a.2.map (fun p : ℕ => (p:ℝ)-2)).prod = (a.1:ℝ) := by
    have hh := congrArg (fun x : ℚ => (x:ℝ)) hcoef
    push_cast at hh
    simpa [List.map_map,Function.comp_def] using hh
  have hprod : 0 ≤ (a.2.map (fun p : ℕ => (p:ℝ)-2)).prod := by
    rw [←List.prod_toFinset _ hd]
    apply Finset.prod_nonneg
    intro p hp
    have hr : (3:ℝ) ≤ p := by exact_mod_cast (indexed_prime_bounds a ha (List.mem_toFinset.mp hp)).1
    linarith
  have hcpos : 0 ≤ (a.1:ℝ) := hreal ▸ mul_nonneg (abs_nonneg _) hprod
  have hw : (∏ p ∈ a.2.toFinset, primeCost half p) =
      (a.2.map (fun p : ℕ => (p:ℝ)-2)).prod *
      (if half then (a.2.map (fun p => Real.sqrt (localSpacing p))).prod else 1) := by
    rw [Finset.prod_congr rfl (fun p hp =>
      normalized_weight half (indexed_prime_bounds a ha (List.mem_toFinset.mp hp)).1),
      Finset.prod_mul_distrib,List.prod_toFinset _ hd]
    cases half <;> simp [List.prod_toFinset _ hd]
  rw [momentWeight,hw,hlog,full_coefficient _ hs,he,abs_of_nonneg hcpos,←hreal]
  ring

theorem full_moment_eq (half : Bool) (k : ℕ) :
    nontrivialMoment (upperCoefficient signedModulus fullPrimes) (momentWeight half k) fullPrimes =
      conductorMoment half k := by
  let g := fun f => momentWeight half k f * |upperCoefficient signedModulus fullPrimes f|
  let good := activeMasks.erase ∅
  have hsub : good ⊆ fullPrimes.powerset := fun f hf =>
    Finset.mem_powerset.mpr ((active_membership f).mp (Finset.mem_erase.mp hf).2).1
  have he : nontrivialMoment (upperCoefficient signedModulus fullPrimes) (momentWeight half k) fullPrimes =
      ∑ f ∈ good, g f := by
    unfold nontrivialMoment
    symm
    apply Finset.sum_subset_zero_on_sdiff hsub
    · intro f hf
      obtain ⟨hf,hout⟩ := Finset.mem_sdiff.mp hf
      by_cases hn : f.Nonempty
      · have h' : f ∉ activeMasks := fun h => hout (Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hn,h⟩)
        simp [inactive_zero f (Finset.mem_powerset.mp hf) h',hn]
      · simp [hn]
    · intro f hf
      have hn := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hf).1
      simp [g,hn]
  rw [he,show good = (indexedPrimeConductors.map (fun a => a.2.toFinset)).toFinset by
    exact selected_directory.symm,List.sum_toFinset g selected_unique,List.map_map,conductorMoment_by_primeLists]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact weighs_selected half k a ha

def omitted (N : ℕ) : Finset ℕ := fullPrimes.filter (fun p => p ∣ N)

private theorem retained_eq (N : ℕ) : fullPrimes \ omitted N = sievePrimes N := by
  ext p
  simp only [omitted,sievePrimes,fullPrimes,retained,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_union]
  tauto

/-- The normalized conductor moment of precisely the primitive projectors in
the switched Mellin expansion, after omitting every small prime dividing N. -/
def arithmeticMoment (N : ℕ) (half : Bool) (k : ℕ) : ℝ :=
  (∏ p ∈ omitted N, localSurvival p) * ∑ f ∈ (sievePrimes N).powerset,
    if f.Nonempty then momentWeight half k f * ‖conductorCoefficient N f‖ else 0

theorem arithmeticMoment_le_full (N : ℕ) (half : Bool) (k : ℕ) :
    arithmeticMoment N half k ≤ conductorMoment half k := by
  have h := sieve_deletion_moment signedModulus half k fullPrimes (omitted N) (Finset.filter_subset _ _)
    (fun p hp => (full_valid p hp).2)
  rw [full_moment_eq,retained_eq] at h
  simpa only [arithmeticMoment,nontrivialMoment,actual_coefficient,Complex.norm_real,Real.norm_eq_abs] using h

theorem six_arithmetic_moments (N : ℕ) :
    arithmeticMoment N false 0 < 166.575 ∧ arithmeticMoment N false 1 < 1433.487 ∧
    arithmeticMoment N false 2 < 12916.281 ∧ arithmeticMoment N true 0 < 11.3860 ∧
    arithmeticMoment N true 1 < 80.7824 ∧ arithmeticMoment N true 2 < 637.8431 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := six_conductor_moments
  exact ⟨(arithmeticMoment_le_full _ _ _).trans_lt h₁,(arithmeticMoment_le_full _ _ _).trans_lt h₂,
    (arithmeticMoment_le_full _ _ _).trans_lt h₃,(arithmeticMoment_le_full _ _ _).trans_lt h₄,
    (arithmeticMoment_le_full _ _ _).trans_lt h₅,(arithmeticMoment_le_full _ _ _).trans_lt h₆⟩

end
end ChenSections.LowerSwitchedProofFullMoments
