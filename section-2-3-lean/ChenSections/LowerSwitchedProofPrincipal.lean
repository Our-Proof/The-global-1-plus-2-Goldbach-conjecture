import ChenSections.LowerSwitchedProofFactorization
import ChenSections.SharedWindowsLongUniform

/-! The actual principal mass is bounded by the two positive rectangular long
prime sums. The Mellin argument here retains the original value of log N. -/

namespace ChenSections.LowerSwitchedProofPrincipal

open LowerSwitchedProof LowerSwitchedProofProjection LowerSwitchedProofFactorization LowerSwitch LongWindows Real
open scoped BigOperators Classical
noncomputable section

def rampReciprocal (p : ℕ) := clippedRamp 15.0875 (log p)/(p:ℝ)

def outerPrimes (N : ℕ) := shortPrimes N (65/16) 12.625
def innerPrimes (N : ℕ) : Finset ℕ := (longPrimes N).filter (fun r : ℕ => 15.0875 ≤ log r ∧ log r < 24)

theorem outer_spec {N q : ℕ} (h : q ∈ outerPrimes N) :
    q.Prime ∧ 65/16 < log q ∧ log q ≤ 12.625 := (Finset.mem_filter.mp h).2

theorem inner_spec {N p : ℕ} (h : p ∈ innerPrimes N) :
    p.Prime ∧ 15.0875 ≤ log p ∧ log p < 24 :=
  ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2,(Finset.mem_filter.mp h).2⟩

private theorem window_le_ramp (l u : ℝ) : longWindow l u ≤ clippedRamp 15.0875 u := by
  unfold longWindow clippedRamp
  apply le_min
  · exact max_le zero_le_one (min_le_left _ _)
  · apply max_le_max le_rfl
    refine ((min_le_right _ _).trans (min_le_left _ _)).trans_eq ?_
    ring

private theorem ramp_lower {l u : ℝ} (h : longWindow l u ≠ 0) : 15.0875 ≤ u := by
  by_contra! hh
  have hx : (u-(243/16-0.1))/0.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hh.le.trans_eq (by norm_num))) (by norm_num)
  exact h (max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hx)))

private def rectangleTerm (N : ℕ) (t : Triple) :=
  (1/(t.1:ℝ))*(rampReciprocal t.2.1*(rampReciprocal t.2.2*
    positiveProfile (log N-log t.1-log t.2.1-log t.2.2)))

private theorem rect_nonneg (N : ℕ) (t : Triple) : 0 ≤ rectangleTerm N t := by
  have hw (p : ℕ) : 0 ≤ rampReciprocal p := div_nonneg (clippedRamp_bounds _ _).1 (Nat.cast_nonneg _)
  exact mul_nonneg (by positivity) (mul_nonneg (hw _) (mul_nonneg (hw _) (positiveProfile_nonneg _)))

private theorem amplitude_bound {N : ℕ} (hN : 0 < N) (hhi : log N ≤ 43) (t : Triple)
    (ht : t ∈ enlargedTriples N) (hne : amplitude N t ≠ 0) :
    t ∈ outerPrimes N ×ˢ (innerPrimes N ×ˢ innerPrimes N) ∧
    amplitude N t ≤ ((N:ℝ)/6)*(129/2)*rectangleTerm N t := by
  rcases t with ⟨q,r,s⟩
  obtain ⟨hbox,hq,hr,hs,hm,hlo,hup⟩ := Finset.mem_filter.mp ht
  obtain ⟨hqN,hrr⟩ := Finset.mem_product.mp hbox
  obtain ⟨hrN,hsN⟩ := Finset.mem_product.mp hrr
  have hrw : longWindow (shortLeft q) (log r) ≠ 0 := fun he => hne (by simp [amplitude,he])
  have hsw : longWindow (shortLeft q) (log s) ≠ 0 := fun he => hne (by simp [amplitude,he])
  have hrmin := ramp_lower hrw
  have hsmin := ramp_lower hsw
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hr' : (0:ℝ) < r := by exact_mod_cast hr.pos
  have hs' : (0:ℝ) < s := by exact_mod_cast hs.pos
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hp : 0 < (q:ℝ)*r*s := by positivity
  have hm' : (q:ℝ)*r*s < N := by exact_mod_cast hm
  have he : log ((q:ℝ)*r*s) = log q+log r+log s := by
    rw [log_mul (mul_pos hq' hr').ne' hs'.ne',log_mul hq'.ne' hr'.ne']
  have htlog := log_lt_log hp hm'
  rw [he] at htlog
  constructor
  · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hqN,hq,hlo,hup⟩,Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrN,hr⟩,hrmin,by linarith⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsN,hs⟩,hsmin,by linarith⟩⟩⟩
  · let x := (q:ℝ)*r*s/N
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hxl : x ≤ 1 := (div_le_one hN').mpr hm'.le
    have he' : exp (-(log N-log q-log r-log s)) = x := by
      rw [show -(log (N:ℝ)-log q-log r-log s) = log ((q:ℝ)*r*s)-log N by rw [he]; ring,
        exp_sub,exp_log hp,exp_log hN']
    have hpr : positiveProfile (log N-log q-log r-log s) = x*switchedWeight x := by
      rw [positiveProfile,max_eq_left (by linarith),profile,he']
    have hW := switchedWeight_nonneg hx hxl
    have hL : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast hN)
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hW)
        (le_max_left 0 _ : 0 ≤ longWindow (shortLeft q) (log r)))
      (le_max_left 0 _ : 0 ≤ longWindow (shortLeft q) (log s))
    have hh := mul_le_mul (window_le_ramp (shortLeft q) (log r)) (window_le_ramp (shortLeft q) (log s))
      (le_max_left 0 _) (clippedRamp_bounds _ _).1
    have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 43) hW)
    simp only [amplitude,product,Prod.fst,Prod.snd,Nat.cast_mul]
    change log N*switchedWeight x*longWindow (shortLeft q) (log r)*longWindow (shortLeft q) (log s)/4 ≤ _
    simp only [rectangleTerm,rampReciprocal,hpr,Prod.fst,Prod.snd]
    have hrhs : ((N:ℝ)/6)*(129/2)*(1/(q:ℝ)*
      (clippedRamp 15.0875 (log r)/(r:ℝ)*(clippedRamp 15.0875 (log s)/(s:ℝ)*(x*switchedWeight x)))) =
      43*switchedWeight x*(clippedRamp 15.0875 (log r)*clippedRamp 15.0875 (log s))/4 := by
      dsimp [x]
      field_simp [hN'.ne',hq'.ne',hr'.ne',hs'.ne'] <;> ring
    rw [hrhs]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine h.trans ?_
    simpa only [mul_assoc,longWindow] using hh'

theorem principal_rectangle {N : ℕ} (hN : 0 < N) (hhi : log N ≤ 43) :
    principalMass N ≤ ((N:ℝ)/6)*(129/2)*
      ∑ q ∈ outerPrimes N, (1/(q:ℝ))*(∑ r ∈ innerPrimes N, rampReciprocal r*
        ∑ s ∈ innerPrimes N, rampReciprocal s*positiveProfile (log N-log q-log r-log s)) := by
  let s := (enlargedTriples N).filter (fun t => amplitude N t ≠ 0)
  let R := outerPrimes N ×ˢ (innerPrimes N ×ˢ innerPrimes N)
  let c : ℝ := ((N:ℝ)/6)*(129/2)
  have hs : s ⊆ R := fun t ht =>
    (amplitude_bound hN hhi t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2).1
  have he : (∑ t ∈ s, amplitude N t) = principalMass N := by
    unfold s principalMass
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun t _ => by by_cases h : amplitude N t = 0 <;> simp [h])
  have h₁ : (∑ t ∈ s, amplitude N t) ≤ ∑ t ∈ s, c*rectangleTerm N t :=
    Finset.sum_le_sum (fun t ht => (amplitude_bound hN hhi t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2).2)
  have h₂ := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t => c*rectangleTerm N t) hs
    (fun t _ _ => mul_nonneg (by dsimp [c]; positivity) (rect_nonneg N t))
  rw [he] at h₁
  refine (h₁.trans h₂).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_product]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_product,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp [rectangleTerm,Finset.mul_sum]

end
end ChenSections.LowerSwitchedProofPrincipal
