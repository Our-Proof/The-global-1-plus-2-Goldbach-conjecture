import ChenSections.LowerSwitchedProofOuter
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace ChenSections.LongWindows

open Real Set LowerSwitchedProofOuter
noncomputable section

private theorem logKernel_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt logKernel (((1+x)⁻¹*(1+x/2)-log (1+x)/2)/(1+x/2)^2) x := by
  have ha : 0 < 1+x := by linarith
  have hb : 0 < 1+x/2 := by linarith
  have hlog := (hasDerivAt_log ha.ne').comp x ((hasDerivAt_id x).const_add 1)
  have h := hlog.div (((hasDerivAt_id x).div_const 2).const_add 1) hb.ne'
  convert h using 1
  · rfl
  · simp only [id_eq,mul_one,Function.comp_apply]
    ring

private theorem logKernel_monotone : MonotoneOn logKernel (Set.Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x hx => (logKernel_deriv hx.1).continuousAt.continuousWithinAt
  · exact fun x hx => (logKernel_deriv (interior_subset hx).1).differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨hl,hu⟩ := interior_subset hx
    rw [(logKernel_deriv hl).deriv]
    apply div_nonneg _ (sq_nonneg _)
    have hpos : 0 < 1+x := by linarith
    have hlr : (1/2:ℝ) ≤ (1+x)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hpos (show 1+x≤2 by linarith)
    have hm := mul_le_mul hlr (show (1:ℝ) ≤ 1+x/2 by linarith) zero_le_one (inv_nonneg.mpr hpos.le)
    have hlog := log_le_sub_one_of_pos hpos
    linarith

theorem continuousKernel_monotone : MonotoneOn continuousKernel (Set.Icc (2*(243/16)) 39) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a-2*(243/16) := sub_nonneg.mpr ha.1
  have hb' : 0 ≤ b-2*(243/16) := sub_nonneg.mpr hb.1
  unfold continuousKernel
  rw [max_eq_left ha',max_eq_left hb']
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply logKernel_monotone
  · exact ⟨by positivity,by apply (div_le_iff₀ (by norm_num)).mpr; linarith [ha.2]⟩
  · exact ⟨by positivity,by apply (div_le_iff₀ (by norm_num)).mpr; linarith [hb.2]⟩
  · exact div_le_div_of_nonneg_right (sub_le_sub_right hab _) (by norm_num)

theorem continuousKernel_nonnegative (w : ℝ) : 0 ≤ continuousKernel w := by
  unfold continuousKernel logKernel
  have hz : 0 ≤ max (w-2*(243/16)) 0/(243/16) := div_nonneg (le_max_right _ _) (by norm_num)
  exact div_nonneg (div_nonneg (log_nonneg (by linarith)) (by linarith)) (by norm_num)

theorem continuousKernel_continuous : Continuous continuousKernel := by
  unfold continuousKernel logKernel
  apply Continuous.div_const
  apply Continuous.div
  · apply Continuous.log (by fun_prop)
    intro w
    positivity
  · fun_prop
  · intro w
    positivity

end
end ChenSections.LongWindows
