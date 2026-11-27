import ChenSections.LowerSwitchedProofOuterIntegrals
import ChenSections.LowerSwitchedProofOuterSpecification
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Relating the integer quadrature witnesses to actual prime and Mellin sums. -/

namespace ChenSections.LowerSwitchedProofOuterCertificate

open LowerSwitchedProofOuter LowerSwitchedProofOuterIntegrals
open LowerSwitchedProofOuterData LowerSwitchedProofOuterChecks
open scoped Classical BigOperators
noncomputable section

variable [verification : VerifiedGrid]
include verification

private theorem powers (n : ℕ) (hn : n ≤ 1918) :
    (lowerPower n:ℝ)/scale ≤ Real.exp (-1/32:ℝ)^n ∧
    Real.exp (-1/32:ℝ)^n ≤ (upperPower n:ℝ)/scale := by
  induction n with
  | zero =>
    rw [VerifiedGrid.powers.1,VerifiedGrid.powers.2.1]
    norm_num [scale]
  | succ n ih =>
    obtain ⟨hlo,hhi⟩ := ih (by omega)
    obtain ⟨hs,ht⟩ := VerifiedGrid.powers.2.2 n (Finset.mem_range.mpr (by omega))
    have hl : (lowerPower (n+1):ℝ) * scale ≤ (lowerPower n:ℝ) * 969233234475 := by exact_mod_cast hs
    have hu : (upperPower n:ℝ) * 969233234477 ≤ (upperPower (n+1):ℝ) * scale := by exact_mod_cast ht
    rw [pow_succ]
    have h₁ := mul_le_mul hlo exponential_base.1 (by norm_num) (by positivity)
    have h₂ := mul_le_mul hhi exponential_base.2 (Real.exp_pos _).le (by positivity)
    norm_num only [scale,Nat.cast_ofNat] at hl hu h₁ h₂ ⊢
    constructor <;> linarith only [hl,hu,h₁,h₂]

theorem cell_bound (j : ℕ) (hj : j < 274) : cellMass j ≤ (densityMass j:ℝ)/scale := by
  have h := VerifiedGrid.cells j (Finset.mem_range.mpr hj)
  unfold positiveTerms negativeTerms at h
  have hnum : 54180*(upperPower (2*j):ℝ)+36960*(upperPower (3*(j+1)):ℝ)+
        315*(upperPower (4*j):ℝ)+84*(upperPower (5*j):ℝ)+35*(upperPower (6*j):ℝ)+90*(upperPower (7*j):ℝ)
      ≤ 108360*(densityMass j:ℝ)+ (54180*(lowerPower (2*(j+1)):ℝ)+36960*(lowerPower (3*j):ℝ)+
        315*(lowerPower (4*(j+1)):ℝ)+84*(lowerPower (5*(j+1)):ℝ)+35*(lowerPower (6*(j+1)):ℝ)+
        90*(lowerPower (7*(j+1)):ℝ)) := by exact_mod_cast h
  have hpow (k : ℕ) (hk : k ≤ 7) (t : ℕ) (ht : t ≤ j+1) := powers (k*t)
    (calc
      k*t ≤ 7*274 := Nat.mul_le_mul hk (by omega)
      _ = 1918 := rfl)
  have lo k hk t ht := (hpow k hk t ht).1
  have hi k hk t ht := (hpow k hk t ht).2
  rw [cell_exact_powers]
  unfold powerCombination
  dsimp only
  norm_num only [scale,Nat.cast_ofNat] at lo hi ⊢
  linarith only [hnum,hi 2 (by decide) j (by omega),lo 2 (by decide) (j+1) le_rfl,
    lo 3 (by decide) j (by omega),hi 3 (by decide) (j+1) le_rfl,
    hi 4 (by decide) j (by omega),lo 4 (by decide) (j+1) le_rfl,
    hi 5 (by decide) j (by omega),lo 5 (by decide) (j+1) le_rfl,
    hi 6 (by decide) j (by omega),lo 6 (by decide) (j+1) le_rfl,
    hi 7 (by decide) j (by omega),lo 7 (by decide) (j+1) le_rfl]

omit verification in
private theorem ceil_ratio (a b : ℕ) (hb : 0 < b) :
    (a:ℝ)/b ≤ ((a+b-1)/b:ℕ) := by
  have he := Nat.mod_add_div (a+b-1) b
  rw [Nat.mul_comm b] at he
  have hr := Nat.mod_lt (a+b-1) hb
  have hh : a ≤ ((a+b-1)/b)*b := by omega
  exact (div_le_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast hh)

omit verification in
theorem envelope_bound (i j : ℕ) :
    cellEnvelope i j ≤ (envelopeNumerator (274-i-j):ℝ)/scale := by
  let k := 274-i-j
  have h := ceil_ratio (k*scale) (486+k) (by omega)
  change (k:ℝ)/(486+k) ≤ (((k*scale+(486+k)-1)/(486+k):ℕ):ℝ)/scale
  push_cast at h
  apply (le_div_iff₀ (by norm_num [scale])).mpr
  convert h using 1
  ring

omit verification in
private theorem first_boundary : Real.exp (65/16:ℝ)<59 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mp
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64/59)
  rw [Real.log_div (by norm_num) (by norm_num),show (64:ℝ)=2^6 by norm_num,Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem boundary (i : ℕ) (hi : i ≤ 274) :
    Real.exp (65/16+cellEndpoint i) < (edge i:ℝ) := by
  have h i (hi : i ≤ 274) : Real.exp (65/16+cellEndpoint i) < (threshold i:ℝ)/scale := by
    induction i with
    | zero =>
      norm_num [cellEndpoint,VerifiedGrid.thresholds.1,scale]
      exact first_boundary
    | succ i ih =>
      have ht := (VerifiedGrid.thresholds.2.2.1 i (Finset.mem_range.mpr (by omega))).1
      have hnum : (threshold i:ℝ)*103178 ≤ (threshold (i+1):ℝ)*100000 := by exact_mod_cast ht
      have he := Real.exp_bound' (x:=(1/32:ℝ)) (by norm_num) (by norm_num) (n:=6) (by decide)
      have hr : Real.exp (1/32:ℝ) ≤ 103178/100000 := by
        apply he.trans
        norm_num [Finset.sum_range_succ,Nat.factorial]
      have hs : 65/16+cellEndpoint (i+1) = 65/16+cellEndpoint i+1/32 := by
        unfold cellEndpoint
        push_cast
        ring
      rw [hs,Real.exp_add]
      refine (mul_lt_mul_of_pos_right (ih (by omega)) (Real.exp_pos _)).trans_le ?_
      have hu := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (threshold i:ℝ)/scale)
      norm_num only [scale,Nat.cast_ofNat] at hu ⊢
      linarith only [hu,hnum]
  have he := VerifiedGrid.thresholds.2.2.2 i (Finset.mem_range.mpr (by omega))
  exact (h i hi).trans_le ((div_le_iff₀ (by norm_num [scale])).mpr (by exact_mod_cast he))

omit verification in
private theorem cell_nonnegative (j : ℕ) : 0 ≤ cellMass j := by
  apply intervalIntegral.integral_nonneg
  · dsimp [cellEndpoint]
    push_cast
    linarith
  · intro v hv
    exact density_nonnegative ((by positivity : 0 ≤ (j:ℝ)/32).trans hv.1)

def innerNumerator (i : ℕ) : ℕ := ∑ j ∈ Finset.range 274, densityMass j * envelopeNumerator (274-i-j)

theorem integer_grid (i : ℕ) {u : ℝ} (hu : 65/16+cellEndpoint i ≤ u) :
    sharpOuterTerm u ≤ (344/81)*(innerNumerator i:ℝ)/(scale:ℝ)^2 := by
  refine (sharpOuterTerm_le_grid i hu).trans ?_
  have h (j) (hj : j ∈ Finset.range 274) := mul_le_mul (cell_bound j (Finset.mem_range.mp hj))
    (envelope_bound i j) (by unfold cellEnvelope; positivity) (by positivity)
  have hs := Finset.sum_le_sum h
  have he : (∑ j ∈ Finset.range 274, (densityMass j:ℝ)/scale *
      ((envelopeNumerator (274-i-j):ℝ)/scale)) = (innerNumerator i:ℝ)/(scale:ℝ)^2 := by
    unfold innerNumerator
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he] at hs
  rw [show (129/2:ℝ)/(243/16) = 344/81 by norm_num]
  exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans_eq (by ring)

private theorem at_first_edge {q : ℕ} (hq : q.Prime) (hl : 65/16 < Real.log q) : edge 0 ≤ q := by
  rw [VerifiedGrid.thresholds.2.1]
  by_contra! hlt
  have hsmall : ∀ p ∈ Finset.range 59, Nat.Prime p → p ≤ 53 := by decide +kernel
  have hle := hsmall q (Finset.mem_range.mpr hlt) hq
  have h₁ : (2.71:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₂ := pow_lt_pow_left₀ h₁ (by norm_num : (0:ℝ) ≤ 2.71) (by decide : 4 ≠ 0)
  rw [←Real.exp_nat_mul] at h₂
  have h₃ := Real.exp_le_exp.mpr (show ((4:ℕ):ℝ)*1 ≤ 65/16 by norm_num)
  have h₄ := (Real.lt_log_iff_exp_lt (by exact_mod_cast hq.pos)).mp hl
  have h₅ : (q:ℝ) ≤ 53 := by exact_mod_cast hle
  norm_num at h₂
  linarith

private theorem prime_support {q : ℕ} (hq : q.Prime) (hl : 65/16 < Real.log q)
    (hu : Real.log q ≤ 12.625) : q ∈ Finset.Ico (edge 0) (edge 274) := by
  apply Finset.mem_Ico.mpr
  refine ⟨at_first_edge hq hl,?_⟩
  have he := boundary 274 (by decide)
  have harg : 65/16+cellEndpoint 274 = (12.625:ℝ) := by norm_num [cellEndpoint]
  rw [harg] at he
  have hq' := Real.exp_le_exp.mpr hu
  rw [Real.exp_log (by exact_mod_cast hq.pos)] at hq'
  exact_mod_cast hq'.trans_lt he

private theorem edge_le (i : ℕ) (hi : i ≤ 274) : edge 0 ≤ edge i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (ih (by omega)).trans (VerifiedGrid.thresholds.2.2.1 i (Finset.mem_range.mpr (by omega))).2.le

private theorem interval_partition (f : ℕ → ℝ) (i : ℕ) (hi : i ≤ 274) :
    (∑ q ∈ Finset.Ico (edge 0) (edge i), f q) =
      ∑ j ∈ Finset.range i, ∑ q ∈ Finset.Ico (edge j) (edge (j+1)), f q := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,←ih (by omega)]
    exact (Finset.sum_Ico_consecutive f (edge_le i (by omega))
      (VerifiedGrid.thresholds.2.2.1 i (Finset.mem_range.mpr (by omega))).2.le).symm

omit verification in
private theorem rounded_harmonic (q : ℕ) (hq : 0 < q) :
    1/(q:ℝ) ≤ (((scale+q-1)/q:ℕ):ℝ)/scale := by
  apply (le_div_iff₀ (by norm_num [scale])).mpr
  convert ceil_ratio scale q hq using 1
  ring

/-- The bound for the actual primes in the short logarithmic window. The
finite certificate includes every prime, and either endpoint may be removed. -/
theorem sharp_outer_bound_of_prime_bins
    (hprimeBins : ∀ i ∈ Finset.range 274, roundedPrimeMass (edge i) (edge (i+1)) ≤ primeMass i)
    (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ 65/16 < Real.log q ∧ Real.log q ≤ 12.625) :
    (∑ q ∈ Q, sharpOuterTerm (Real.log q)/(q:ℝ)) < 0.161334 := by
  let f := fun q : ℕ => if q ∈ Q then sharpOuterTerm (Real.log q)/(q:ℝ) else 0
  have hsub : Q ⊆ Finset.Ico (edge 0) (edge 274) :=
    fun q h => prime_support (hQ q h).1 (hQ q h).2.1 (hQ q h).2.2
  have he : (∑ q ∈ Q, sharpOuterTerm (Real.log q)/(q:ℝ)) =
      ∑ q ∈ Finset.Ico (edge 0) (edge 274), f q := by
    have hfilter : (Finset.Ico (edge 0) (edge 274)).filter (· ∈ Q) = Q := by
      ext q
      simp only [Finset.mem_filter,and_iff_right_iff_imp]
      exact fun h => hsub h
    simp only [f,←Finset.sum_filter,hfilter]
  rw [he,interval_partition f 274 (by decide)]
  have hbin (i : ℕ) (hi : i ∈ Finset.range 274) :
      (∑ q ∈ Finset.Ico (edge i) (edge (i+1)), f q) ≤
        (344/81)*(primeMass i:ℝ)*(innerNumerator i:ℝ)/(scale:ℝ)^3 := by
    let inner := (344/81)*(innerNumerator i:ℝ)/(scale:ℝ)^2
    have hpos : 0 ≤ inner := by dsimp [inner]; positivity
    have hp (q) (hq : q ∈ Finset.Ico (edge i) (edge (i+1))) : f q ≤
        (((if q.Prime then (scale+q-1)/q else 0 : ℕ):ℝ)/scale)*inner := by
      by_cases hmem : q ∈ Q
      · have hprime := (hQ q hmem).1
        have hlow : 65/16+cellEndpoint i < Real.log q := by
          apply (Real.lt_log_iff_exp_lt (by exact_mod_cast hprime.pos)).mpr
          exact (boundary i (Finset.mem_range.mp hi).le).trans_le
            (by exact_mod_cast (Finset.mem_Ico.mp hq).1)
        have hg := integer_grid i hlow.le
        have hq' := rounded_harmonic q hprime.pos
        rw [show f q = sharpOuterTerm (Real.log q)/q by simp [f,hmem],ite_eq_left hprime]
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hg (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right (by simpa [one_div] using hq') hpos)
      · rw [show f q=0 by simp [f,hmem]]
        positivity
    have hraw := Finset.sum_le_sum hp
    have hm := hprimeBins i hi
    have ha : (roundedPrimeMass (edge i) (edge (i+1)):ℝ) ≤ primeMass i := by exact_mod_cast hm
    have hb : (∑ q ∈ Finset.Ico (edge i) (edge (i+1)),
          (((if q.Prime then (scale+q-1)/q else 0 : ℕ):ℝ)/scale)*inner) =
        (roundedPrimeMass (edge i) (edge (i+1)):ℝ)/scale*inner := by
      rw [←Finset.sum_mul,←Finset.sum_div]
      simp [roundedPrimeMass]
    rw [hb] at hraw
    refine hraw.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by positivity))
      hpos).trans_eq ?_)
    dsimp [inner]
    ring
  have hs := Finset.sum_le_sum hbin
  have htotal : (∑ i ∈ Finset.range 274,
      (344/81)*(primeMass i:ℝ)*(innerNumerator i:ℝ)/(scale:ℝ)^3) =
      (344/81)*(rectangleTotal:ℝ)/(scale:ℝ)^3 := by
    unfold rectangleTotal
    push_cast
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    unfold innerNumerator
    push_cast
    ring
  rw [htotal] at hs
  apply hs.trans_lt
  have htotal' : (129:ℝ)*16*100000000*(rectangleTotal:ℝ) < 16133400*486*(scale:ℝ)^3 := by
    exact_mod_cast VerifiedGrid.total
  norm_num only [scale,Nat.cast_ofNat] at htotal' ⊢
  linarith only [htotal']

end
end ChenSections.LowerSwitchedProofOuterCertificate
