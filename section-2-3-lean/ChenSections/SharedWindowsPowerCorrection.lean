import ChenSections.SharedWindowsPowerCover
import ChenSections.SharedWindowsPowerColumn
import ChenSections.SharedWindowsPowerSupport

namespace ChenSections.LongWindowsPower
open Real Finset LowerSwitchedProofShort LowerSwitchedProofLongNumerics
noncomputable section

set_option maxRecDepth 8192

private theorem charge_covered {left : ℝ} {upper n : ℕ} (hn : charge left n≠0)
    (hu : plateauEnd left+1≤24.85)
    (hs : ∀ p : ℕ, p.Prime → 15.0875≤2*log p → 2*log p≤plateauEnd left+1 → p∈squareBases upper) :
    n ∈ (candidates upper).image (fun a => a.1^a.2) := by
  obtain ⟨p,k,hp,hk,rfl,hlo,hhi⟩ := charge_support hn
  apply mem_image.mpr
  refine ⟨(p,k),?_,rfl⟩
  simp only [candidates,mem_union,mem_product,mem_singleton,mem_Icc]
  by_cases h : k=2
  · subst k
    norm_num only [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hlo hhi
    exact Or.inl (Or.inl (Or.inl ⟨hs p hp (by linarith only [hlo]) (by linarith only [hhi]),rfl⟩))
  · have hsize := power_size (pow_pos hp.pos _) hlo.le (hhi.le.trans hu)
    obtain ⟨h35,h3,h4,h6⟩ := higher_support hp (by omega) hsize.2
    by_cases h' : k=3
    · exact Or.inl (Or.inl (Or.inr ⟨h3 h',h'⟩))
    · by_cases h'' : k≤5
      · exact Or.inl (Or.inr ⟨h4 (by omega),by omega,h''⟩)
      · exact Or.inr ⟨h6 (by omega),by omega,h35⟩

private theorem fee_bound {left : ℝ} {upper : ℕ} (hu : plateauEnd left+1 ≤ 24.85)
    (a : ℕ × ℕ) (ha : a ∈ candidates upper) : charge left (a.1^a.2) ≤ fee a := by
  rcases a with ⟨p,k⟩
  have hpk : p.Prime ∧ 2≤k := by
    simp only [candidates,mem_union,mem_product,mem_singleton,mem_Icc] at ha
    rcases ha with (((⟨h,rfl⟩|⟨h,rfl⟩)|⟨h,hk⟩)|⟨h,hk⟩)
    · exact ⟨(mem_filter.mp h).2,by decide⟩
    · exact ⟨(mem_filter.mp h).2,by decide⟩
    · exact ⟨(mem_filter.mp h).2,by omega⟩
    · exact ⟨(mem_filter.mp h).2,by omega⟩
  obtain ⟨hp,hk⟩ := hpk
  change charge left (p^k) ≤ fee (p,k)
  have hflat : charge left (p^k) ≤ 1/((k:ℝ)*sqrt (p^k:ℕ)) := by
    calc
      _ ≤ _ := charge_primePower_le hp (by omega : 0<k) left
      _ ≤ (1/(k:ℝ))*1/sqrt (p^k:ℕ) := by
        gcongr; exact (window_bound _ _).2
      _ = _ := by rw [mul_one,div_div]
  by_cases hk2 : k=2
  · subst k
    simpa [fee,Nat.cast_pow,Real.sqrt_sq (show 0≤(p:ℝ) by positivity)] using hflat
  by_cases h0 : charge left (p^k)=0
  · rw [h0]; exact fee_nonneg _
  obtain ⟨_,_,_,_,_,hlo,hhi⟩ := charge_support h0
  have hsize := power_size (pow_pos hp.pos k) hlo.le (hhi.le.trans hu)
  have hlarge (j : ℕ) (hj : 0<j) (hle : j≤k) : charge left (p^k) ≤ 1/((j:ℝ)*1600) := by
    apply hflat.trans
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul (by exact_mod_cast hle) hsize.1 (by norm_num) (by positivity)
  by_cases h3 : k=3
  · simpa [fee,hk2,h3] using hlarge 3 (by decide) (by omega)
  · by_cases h5 : k≤5
    · simpa [fee,hk2,h3,h5] using hlarge 4 (by decide) (by omega)
    · simpa [fee,hk2,h3,h5] using hlarge 6 (by decide) (by omega)

private theorem image_cost (s : Finset (ℕ×ℕ)) (left : ℝ) :
    ∑ n ∈ s.image (fun a => a.1^a.2), charge left n ≤ ∑a∈s, charge left (a.1^a.2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [image_insert,sum_insert ha]
    by_cases hh : a.1^a.2 ∈ s.image (fun b => b.1^b.2)
    · rw [insert_eq_of_mem hh]; linarith [charge_nonneg left (a.1^a.2)]
    · rw [sum_insert hh]; linarith

theorem mangoldt_prime_error {f upper : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) (left v : ℝ)
    (hu : plateauEnd left+1≤24.85)
    (hs : ∀ p : ℕ, p.Prime → 15.0875≤2*log p → 2*log p≤plateauEnd left+1 → p∈squareBases upper) :
    ‖mangoldtColumn N χ left v - longColumn N χ left v‖ ≤
      (∑ p ∈ squareBases upper, 1/(2*(p:ℝ))) + 0.2125 := by
  classical
  apply (mangoldt_to_charge N χ left v).trans
  let s := (range N).filter fun n => charge left n≠0
  have he : ∑ n ∈ range N, charge left n = ∑n∈s,charge left n := by
    unfold s; rw [sum_filter]
    apply sum_congr rfl; intro n hn
    by_cases h : charge left n = 0 <;> simp [h]
  rw [he]
  calc
    _ ≤ ∑n∈(candidates upper).image (fun a => a.1^a.2), charge left n :=
      sum_le_sum_of_subset_of_nonneg (fun n hn => charge_covered (mem_filter.mp hn).2 hu hs)
        (fun n _ _ => charge_nonneg left n)
    _ ≤ _ := image_cost _ _
    _ ≤ ∑a∈candidates upper, fee a := sum_le_sum (fee_bound hu)
    _ ≤ _ := candidates_cost _

theorem first_power_correction {f : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) (v : ℝ) :
    ‖mangoldtColumn N χ (65/16) v - longColumn N χ (65/16) v‖ ≤ 0.4655 := by
  have he : plateauEnd (65/16)+1=24.85 := by norm_num [plateauEnd]
  have h := mangoldt_prime_error N χ (65/16) v he.le
    (fun p hp hlo hhi => (square_support hp hlo).1 (hhi.trans he.le))
  linarith [square_mass_first]

theorem second_power_correction {f : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) (v : ℝ) :
    ‖mangoldtColumn N χ 9 v - longColumn N χ 9 v‖ ≤ 0.3605 := by
  have he : plateauEnd 9+1=19.9125 := by norm_num [plateauEnd]
  have h := mangoldt_prime_error N χ 9 v (by linarith [he])
    (fun p hp hlo hhi => (square_support hp hlo).2 (hhi.trans he.le))
  linarith [square_mass_second]

end
end ChenSections.LongWindowsPower
