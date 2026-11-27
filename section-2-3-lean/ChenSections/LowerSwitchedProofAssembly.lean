import ChenSections.LowerSwitchedProofFamilyIntegral
import ChenSections.LowerSwitchedProofNormalization
import ChenSections.LowerSwitchedProofLong

/-! The first-cell switched charge from pointwise primitive long-prime bounds
and the unsieved principal mass. Both hypotheses concern the actual prime sums. -/

namespace ChenSections.LowerSwitchedProofAssembly

open LowerSwitch LowerSwitchedProof LowerSwitchedProofProjection LowerSwitchedProofCharacters
open LowerSwitchedProofConductors LowerSwitchedProofFactorization LowerSwitchedProofShort
open LowerSwitchedProofFamilyIntegral LowerSwitchedProofCharacterBound LowerSwitchedProofNormalization
open LowerSwitchedProofDensity LowerSwitchedProofBudget LowerSwitchedProofLong PrimitiveCharacters SharedWindows
open scoped BigOperators Classical
noncomputable section

private theorem valid_modulus {N : ℕ} {f : Finset ℕ} (hf : f ∈ nontrivial N) :
    0 < modulus f ∧ Squarefree (modulus f) ∧ Odd (modulus f) := by
  have hs := Finset.mem_powerset.mp (Finset.mem_erase.mp hf).2
  have hp (p) (h : p ∈ f) : p.Prime := (small_prime (hs h)).1
  have ho (p) (h : p ∈ f) : Odd p := by
    have hfull : ∀ p ∈ headPrimes ∪ tailPrimes, Odd p := by decide +kernel
    rcases Finset.mem_union.mp (hs h) with h | h
    · exact hfull _ (Finset.mem_union_left _ (Finset.mem_filter.mp h).1)
    · exact hfull _ (Finset.mem_union_right _ (Finset.mem_filter.mp h).1)
  refine ⟨Finset.prod_pos (fun p h => (hp p h).pos),squarefree_modulus f hp,?_⟩
  exact Finset.prod_induction _ _ (fun _ _ => Odd.mul) odd_one ho

private theorem averaged_window {N : ℕ} (hN : 0 < N) {left right c d h b : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (short : ∀ f ∈ nontrivial N, ∀ v : ℝ,
      (∑ χ ∈ primitiveFamily (modulus f), ‖shortColumn N χ left right v‖)/((modulus f).totient:ℝ) ≤
      density (modulus f)*h+Real.sqrt (density (modulus f)*correction (modulus f))*b)
    (long : LongColumnEstimate N left c d) :
    (∑ f ∈ nontrivial N, ‖conductorCoefficient N f‖ *
      ∑ χ ∈ primitiveFamily (modulus f), ‖primeIntegral N χ left right‖) ≤
      Real.sqrt (N:ℝ)*familyBudget N c d h b := by
  unfold familyBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f hf
  obtain ⟨hp,hfree,ho⟩ := valid_modulus hf
  have hlog : 0 ≤ Real.log (modulus f:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hD : 0 ≤ density (modulus f) := by
    unfold density
    apply Finset.prod_nonneg
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hr : (2:ℝ) ≤ p := by exact_mod_cast hprime.two_le
    exact div_nonneg (by linarith) (by linarith)
  have hm := family_bound hN hp left right (c+d*Real.log (modulus f:ℝ)) d
    (density (modulus f)*h+Real.sqrt (density (modulus f)*correction (modulus f))*b)
    (add_nonneg hc (mul_nonneg hd hlog)) hd
    (add_nonneg (mul_nonneg hD hh) (mul_nonneg (Real.sqrt_nonneg _) hb))
    (short f hf) (fun χ hχ v => (long f hf χ hχ v).trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq ?_
  simp only [conductorWeight,meanFactor,longPolynomial,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem character_budget {N : ℕ} (hN : 0 < N) (hlo : 42.83 ≤ Real.log N)
    (first : LongColumnEstimate N (65/16) 1.60 0.80) (second : LongColumnEstimate N 9 1.21 0.55) :
    ‖characterError N‖ ≤ 0.00836*(((N:ℝ)/6)*Manuscript.lowerProduct N) := by
  have h₁ := averaged_window hN (left:=65/16) (right:=9) (h:=0.94) (b:=60)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun f hf v => short_first N (valid_modulus hf).2.1 (valid_modulus hf).2.2 v) first
  have h₂ := averaged_window hN (left:=9) (right:=12.625) (h:=0.60) (b:=229)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun f hf v => short_second N (valid_modulus hf).2.1 (valid_modulus hf).2.2 v) second
  have he := error_le_two_windows hN
  simp_rw [mul_add] at he
  rw [Finset.sum_add_distrib] at he
  have hlog : 0 ≤ Real.log (N:ℝ)/4 := by linarith
  have hm := (he.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hlog))
  let B := familyBudget N 1.60 0.80 0.94 60+familyBudget N 1.21 0.55 0.60 229
  have hm' : ‖characterError N‖ ≤ ((Real.log N/4)*Real.sqrt (N:ℝ))*B := by
    dsimp [B]; linarith only [hm]
  have hfac : 0 < (Real.log N/4)*Real.sqrt (N:ℝ) := mul_pos (by linarith)
    (Real.sqrt_pos.mpr (by exact_mod_cast hN))
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hm') hfac
  have htotal := mul_le_mul_of_nonneg_right (normalized_prefactor hN hlo) hB
  have hval := add_le_add (familyBudget_bound N (c:=1.60) (d:=0.80) (h:=0.94) (b:=60)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (familyBudget_bound N (c:=1.21) (d:=0.55) (h:=0.60) (b:=229)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hv : 0 ≤ ((N:ℝ)/6)*Manuscript.lowerProduct N := mul_nonneg (by positivity)
    ((by norm_num : (0:ℝ) ≤ 0.16).trans (lowerProduct_coarse N))
  obtain ⟨hfirst,hsecond⟩ := character_piece_budgets (le_refl (0.0000001786:ℝ))
  have hc : 0.0000001786*(normalizationProduct N*B) ≤ 0.00836 := by
    dsimp [B]
    rw [mul_add]
    linarith only [hval,hfirst,hsecond]
  exact (hm'.trans htotal).trans (by
    convert mul_le_mul_of_nonneg_right hc hv using 1 <;> ring)

theorem sharp_charge {N : ℕ} (hN : 0 < N) (hlo : 42.83 ≤ Real.log N) (hhi : Real.log N ≤ 43)
    (hp : principalMass N ≤ 0.169081*((N:ℝ)/6))
    (first : LongColumnEstimate N (65/16) 1.60 0.80) (second : LongColumnEstimate N 9 1.21 0.55) :
    LowerArithmetic.sharpSwitchedHalfCharge N ≤
      (0.169081*1.028068+0.00836+3.1/10^31)*(((N:ℝ)/6)*Manuscript.lowerProduct N) := by
  have hR : (0:ℝ) < N := by exact_mod_cast hN
  have hv := (by norm_num : (0:ℝ) ≤ 0.16).trans (lowerProduct_coarse N)
  have hm : 0 ≤ principalMass N := by
    apply Finset.sum_nonneg
    intro t ht
    have hlt := (Finset.mem_filter.mp ht).2.2.2.2.1
    have hx : (product t:ℝ)/(N:ℝ) ≤ 1 := (div_le_one hR).mpr (by exact_mod_cast hlt.le)
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (switchedWeight_nonneg (by positivity) hx))
      (le_max_left _ _)) (le_max_left _ _)) (by norm_num)
  have hb := mul_le_mul_of_nonneg_left (principal_factor_bound N) hm
  have hc := mul_le_mul_of_nonneg_right hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.028068) hv)
  have he := congrArg Complex.re (enlargedSum_eq N)
  simp only [Complex.add_re,←Complex.ofReal_mul,Complex.ofReal_re] at he
  have hchar := (Complex.re_le_norm (characterError N)).trans (character_budget hN hlo first second)
  linarith only [he,hb,hc,hchar,endpoint_budget N hlo hhi,sharp_charge_le_ordered_sieve N hhi]

end
end ChenSections.LowerSwitchedProofAssembly
