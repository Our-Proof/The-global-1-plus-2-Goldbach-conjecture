import ChenSections.SharedWindowsLongAtomic
import ChenSections.SharedWindowsLongIntegralBound

namespace ChenSections.LongWindows

open Real Set
noncomputable section

/-- Integration and combination of the three slope jumps in the actual
two-piece error. The subtraction at the inner knot is essential. -/
theorem two_piece_error_bound {T b V : ℝ} (hT : T = 15.0875) (hb : T ≤ b) (hb' : b ≤ T+0.1)
    (hV : b ≤ V) (E f g F G : ℝ → ℝ)
    (he : ContinuousOn E (Set.Icc (exp T) (exp V)))
    (herr : ∀ x ∈ Set.Icc (exp T) (exp V), |E x| ≤ 0.047*x^(3/2:ℝ))
    (hF : ContinuousOn F (Set.Icc (exp T) (exp b))) (hG : ContinuousOn G (Set.Icc (exp b) (exp V)))
    (hFb : ∀ x ∈ Set.Icc (exp T) (exp b), |F x| ≤ (3+68)/(x^3*log x))
    (hGb : ∀ x ∈ Set.Icc (exp b) (exp V), |G x| ≤ 3/(x^3*log x))
    (hA : |f (exp T)| ≤ (10*(4/27))/((exp T)^2*T))
    (hB : |g (exp b)-f (exp b)| ≤ (10*(4/27)+1)/((exp b)^2*b))
    (hC : |g (exp V)| ≤ 1/((exp V)^2*V)) :
    momentAction (exp T) (exp b) f F E + momentAction (exp b) (exp V) g G E ≤ 0.000030 := by
  have hpos : 0 < T := by rw [hT]; norm_num
  have hab := exp_le_exp.mpr hb
  have hbc := exp_le_exp.mpr hV
  have h₁ : Set.Icc (exp T) (exp b) ⊆ Set.Icc (exp T) (exp V) := fun _ hx => ⟨hx.1,hx.2.trans hbc⟩
  have h₂ : Set.Icc (exp b) (exp V) ⊆ Set.Icc (exp T) (exp V) := fun _ hx => ⟨hab.trans hx.1,hx.2⟩
  have hfirst := curvature_integral_bound hpos le_rfl hb (by norm_num : (0:ℝ)≤3+68) E F
    (he.mono h₁) hF (fun x hx => herr x (h₁ hx)) hFb
  have hsecond := curvature_integral_bound hpos hb hV (by norm_num : (0:ℝ)≤3) E G
    (he.mono h₂) hG (fun x hx => herr x (h₂ hx)) hGb
  have ha := (abs_le.mp (endpoint_error_bound hpos le_rfl (by norm_num : 0≤(10*(4/27):ℝ))
    (herr _ ⟨le_rfl,hab.trans hbc⟩) hA)).2
  have hm := (abs_le.mp (endpoint_error_bound hpos hb (by norm_num : 0≤(10*(4/27)+1:ℝ))
    (herr _ ⟨hab,hbc⟩) hB)).2
  have hc := (abs_le.mp (endpoint_error_bound hpos (hb.trans hV) zero_le_one
    (herr _ ⟨hab.trans hbc,le_rfl⟩) hC)).1
  have hs := mul_le_mul_of_nonneg_left (short_power_integral hb') (show 0 ≤ 0.047*68/T by positivity)
  have hp : 0 ≤ (0.047*3/T)*2*exp (-V/2) := by positivity
  unfold momentAction
  rw [mul_sub] at hm
  apply le_trans _ (show 0.047/T*exp (-T/2)*(2+6+6.8+20*(4/27)) ≤ 0.000030 by
    simpa only [hT] using ramp_numeric_budget)
  ring_nf at hfirst hsecond ha hm hc hs hp ⊢
  linarith only [hfirst,hsecond,ha,hm,hc,hs,hp]

end
end ChenSections.LongWindows
