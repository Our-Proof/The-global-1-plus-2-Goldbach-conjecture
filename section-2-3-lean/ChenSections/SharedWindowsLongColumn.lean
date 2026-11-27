import ChenSections.SharedWindowsLongAction
import ChenSections.SharedWindowsLongRamp
import ChenSections.SharedWindowsLongPsi

namespace ChenSections.LongWindows

open Real Set Finset ChenSections.UpperSupportProof
noncomputable section

def columnTest (T V : ℝ) := twoPiece (exp T) (exp (min (T+0.1) V)) (exp V)
  (rampKernel T (exp (-V))) (polynomialKernel profilePolynomial 1 1 (exp (-V)))

def columnIntegral (T V : ℝ) :=
  (∫ x in exp T..exp (min (T+0.1) V), rampKernel T (exp (-V)) x) +
  ∫ x in exp (min (T+0.1) V)..exp V, polynomialKernel profilePolynomial 1 1 (exp (-V)) x

private theorem kernel_nonneg {V x : ℝ} (hx : 1 < x) (hxV : x ≤ exp V) :
    0 ≤ polynomialKernel profilePolynomial 1 1 (exp (-V)) x := by
  have h₀ := zero_lt_one.trans hx
  have hz : exp (-V)*x ≤ 1 :=
    (mul_le_mul_of_nonneg_left hxV (exp_pos _).le).trans_eq (by rw [←exp_add,neg_add_cancel,exp_zero])
  exact div_nonneg (profilePolynomial_bounds (mul_pos (exp_pos _) h₀).le hz).1
    (mul_nonneg (pow_nonneg h₀.le _) (pow_nonneg (log_pos hx).le _))

theorem columnTest_nonneg {T V : ℝ} (hT : 0 < T) (hV : T ≤ V) (x : ℝ) : 0 ≤ columnTest T V x := by
  have hT1 := Real.one_lt_exp_iff.mpr hT
  have hbV := exp_le_exp.mpr (min_le_right (T+0.1) V)
  unfold columnTest twoPiece
  split_ifs with ha hb hc
  · exact le_rfl
  · have hx := le_of_not_gt ha
    apply mul_nonneg _ (kernel_nonneg (hT1.trans_le hx) (hb.trans hbV))
    unfold lowerRamp
    have hl := Real.log_le_log (exp_pos T) hx
    rw [log_exp] at hl
    positivity
  · exact kernel_nonneg (hT1.trans_le (le_of_not_gt ha)) hc
  · exact le_rfl

private theorem curvature_continuity {a b : ℝ} (ha : 1 < a) (T scale : ℝ) :
    ContinuousOn (rampCurvature T scale) (Set.Icc a b) ∧
    ContinuousOn (densityCurvature scale) (Set.Icc a b) := by
  constructor <;> intro x hx <;> apply ContinuousAt.continuousWithinAt
  all_goals
    have hx1 := ha.trans_le hx.1
    have hx0 := zero_lt_one.trans hx1
    have hl := log_pos hx1
    first | change ContinuousAt (fun y => rampCurvature T scale y) x
          | change ContinuousAt (fun y => densityCurvature scale y) x
    simp only [rampCurvature,densityCurvature,densitySlope,lowerRamp,polynomialKernel] <;>
      fun_prop (disch := positivity)

theorem mangoldt_ramped_column (hpsi : IntegratedPsiBound) (V : ℝ) (hV : 15.0875 ≤ V) :
    (∑ n ∈ Finset.range ⌈exp V⌉₊, ArithmeticFunction.vonMangoldt n * columnTest 15.0875 V n) ≤
      columnIntegral 15.0875 V + 0.000030 := by
  obtain ⟨constant,herr⟩ := hpsi
  let T : ℝ := 15.0875
  let b := min (T+0.1) V
  let scale := exp (-V)
  have ht : 15 ≤ T := by norm_num [T]
  have ht0 : 0 < T := by linarith
  have hTb : T ≤ b := le_min (by linarith) hV
  have hbV : b ≤ V := min_le_right _ _
  have hbm : b ≤ T+0.1 := min_le_left _ _
  have ha : 1 < exp T := one_lt_exp_iff.mpr ht0
  have hab := exp_le_exp.mpr hTb
  have hbc := exp_le_exp.mpr hbV
  have ha18 : 18 ≤ exp T := by
    have h := Real.sum_le_exp_of_nonneg ht0.le 3
    refine le_trans ?_ h
    norm_num [T,Finset.sum_range_succ,Nat.factorial]
  have hscale (x : ℝ) (hx : x ≤ exp V) : scale*x ≤ 1 :=
    (mul_le_mul_of_nonneg_left hx (exp_pos (-V)).le).trans_eq (by rw [←exp_add,neg_add_cancel,exp_zero])
  have hg (x : ℝ) (hx : x ∈ Set.Icc (exp T) (exp b)) : 0 ≤ lowerRamp T x ∧ lowerRamp T x ≤ 1 := by
    have hx0 := (exp_pos _).trans_le hx.1
    have h₁ := log_le_log (exp_pos _) hx.1
    have h₂ := log_le_log hx0 hx.2
    rw [log_exp] at h₁ h₂
    unfold lowerRamp
    exact ⟨mul_nonneg (by norm_num) (sub_nonneg.mpr h₁),by
      have hcut := sub_le_sub_right (h₂.trans hbm) T
      calc
        _ ≤ 10*((T+0.1)-T) := mul_le_mul_of_nonneg_left hcut (by norm_num)
        _ = 1 := by ring⟩
  have hleft : rampKernel T scale (exp T) = 0 := by simp [rampKernel,lowerRamp]
  have hh := density_endpoint V (ht0.trans_le hV)
  have hright : polynomialKernel profilePolynomial 1 1 scale (exp V) = 0 := hh.1
  have hmid : rampKernel T scale (exp b) = polynomialKernel profilePolynomial 1 1 scale (exp b) := by
    by_cases hm : T+0.1 ≤ V
    · have hb : b = T+0.1 := min_eq_left hm
      unfold rampKernel lowerRamp
      rw [log_exp,hb,show 10*(T+0.1-T)=1 by ring,one_mul]
    · have hb : b = V := min_eq_right (le_of_not_ge hm)
      rw [hb,rampKernel,hright,mul_zero]
  have hF := (curvature_continuity (b:=exp b) ha T scale).1
  have hG := (curvature_continuity (b:=exp V) (ha.trans_le hab) T scale).2
  have he : ContinuousOn (integratedError constant) (Set.Icc (exp T) (exp V)) := by
    unfold integratedError
    apply (integratedPsi_cont _ _).sub
    fun_prop
  have h := psi_compact_two_piece hab hbc constant
    (fun x hx => rampKernel_deriv T scale (ha.trans_le hx.1))
    (fun x hx => rampSlope_deriv T scale (ha.trans_le hx.1)) hF
    (fun x hx => density_hasDerivAt scale ((ha.trans_le hab).trans_le hx.1))
    (fun x hx => densitySlope_hasDerivAt scale ((ha.trans_le hab).trans_le hx.1)) hG
    hleft hmid hright
  have hbound := two_piece_error_bound (T:=T) (b:=b) (V:=V) rfl hTb hbm hbV
    (integratedError constant) (rampSlope T scale) (densitySlope scale)
    (rampCurvature T scale) (densityCurvature scale) he (fun x hx => herr x (ha18.trans hx.1)) hF hG
    (fun x hx => rampCurvature_bound ((exp_pos _).trans_le hx.1)
      (ht.trans (by simpa only [log_exp] using log_le_log (exp_pos _) hx.1))
      (mul_pos (exp_pos _) ((exp_pos _).trans_le hx.1)).le (hscale x (hx.2.trans hbc))
      (hg x hx).1 (hg x hx).2)
    (fun x hx => (density_bounds ((exp_pos _).trans_le hx.1)
      ((ht.trans hTb).trans (by simpa only [log_exp] using log_le_log (exp_pos _) hx.1))
      (mul_pos (exp_pos _) ((exp_pos _).trans_le hx.1)).le (hscale x hx.2)).2.2)
    (ramp_start_slope ht hV) (ramp_knot_slope ht hV) hh.2
  unfold columnTest columnIntegral
  change _ ≤ (_ + _) + _
  rw [h,add_assoc]
  exact add_le_add le_rfl hbound

theorem prime_ramped_column (hpsi : IntegratedPsiBound) {V : ℝ} (hV : 15.0875 ≤ V)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ (p:ℝ) < exp V) :
    (∑ p ∈ s, log p * columnTest 15.0875 V p) ≤ columnIntegral 15.0875 V + 0.000030 :=
  (prime_le_compact_mangoldt s hs (fun n => columnTest_nonneg (by norm_num : (0:ℝ)<15.0875) hV n)).trans
    (mangoldt_ramped_column hpsi V hV)

end
end ChenSections.LongWindows
