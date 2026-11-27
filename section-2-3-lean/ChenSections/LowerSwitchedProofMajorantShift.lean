import ChenSections.LowerSwitchedProofMajorantIntegral
import ChenSections.LowerSwitchedProofPoissonConvolution
import ChenSections.LowerSwitchedProofMellinMoments

/-! The two whole-line integrals after shifting the decreasing envelope by
the radius of the Poisson window. -/

namespace ChenSections.LowerSwitchedProofMajorantShift
open LowerSwitchedProofMajorant LowerSwitchedProofMajorantIntegral LowerSwitchedProofPoissonConvolution
open LowerSwitchedProofLongNumerics MeasureTheory Real Set Filter
open scoped Interval Topology
noncomputable section

private theorem half_of_bounded {f : ℝ → ℝ} (B : ℝ) (h0 : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hi : ∀ R, 0 ≤ R → IntervalIntegrable f volume 0 R)
    (hb : ∀ᶠ R : ℝ in atTop, (∫ x in (0:ℝ)..R, f x) ≤ B) :
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), f x) ≤ B := by
  have hfi (R : ℝ) : IntegrableOn f (Ioc 0 R) := by
    by_cases h : 0 ≤ R
    · exact (hi R h).1
    · simp [Ioc_eq_empty_of_le (le_of_not_ge h)]
  have hnorm : ∀ᶠ R : ℝ in atTop, (∫ x in (0:ℝ)..R, ‖f x‖) ≤ B := by
    filter_upwards [eventually_ge_atTop (0:ℝ),hb] with R hR hB
    refine le_trans (le_of_eq (intervalIntegral.integral_congr ?_)) hB
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    exact Real.norm_of_nonneg (h0 x hx.1)
  have hf := integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 hfi tendsto_id hnorm
  exact ⟨hf,le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id) hb⟩

theorem whole_line {l T : ℝ} (h : Valid l T) :
    Integrable (shifted (envelope l T)) ∧
    Integrable (fun v : ℝ => shifted (envelope l T) v*log (1+|v|/4)) ∧
    (∫ v : ℝ, shifted (envelope l T) v) ≤ 4*massCap l+2*fullIntegral l T ∧
    (∫ v : ℝ, shifted (envelope l T) v*log (1+|v|/4)) ≤
      4*massCap l*log (3/2)+2*fullLogIntegral l T := by
  let g (v : ℝ) := envelope l T (max (v-2) 0)
  let L (v : ℝ) := log (1+v/4)
  have hg0 (v : ℝ) : 0 ≤ g v := envelope_nonnegative h.plateau.le h.pos _
  have hL0 (v : ℝ) (hv : 0 ≤ v) : 0 ≤ L v := log_nonneg (by linarith)
  have hga : Antitone g := (antitone h.plateau.le h.pos).comp_monotone (fun x y hxy =>
    max_le_max (by linarith) le_rfl)
  have hgI (a b : ℝ) : IntervalIntegrable g volume a b := hga.intervalIntegrable
  have hLI {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable (fun x => g x*L x) volume a b := by
    apply (hgI a b).mul_continuousOn
    rw [Set.uIcc_of_le hab]
    intro v hv
    have hpos : 0 < 1+v/4 := by linarith [hv.1]
    exact (show ContinuousAt L v by unfold L; fun_prop (disch := positivity)).continuousWithinAt
  have hlow (x : ℝ) (hx : x ∈ Icc 0 2) : g x = massCap l := by
    change envelope l T (max (x-2) 0) = massCap l
    rw [max_eq_right (by linarith [hx.2] : x-2 ≤ 0)]
    exact if_pos h.pos
  have hhigh (x : ℝ) (hx : 2 ≤ x) : g x = envelope l T (x-2) := by
    unfold g; rw [max_eq_left (by linarith)]
  have hcap : 0 ≤ massCap l := (hg0 0).trans_eq (hlow 0 ⟨le_rfl,by norm_num⟩)
  have hlowI : (∫ x in (0:ℝ)..2, g x) = 2*massCap l := by
    have he := intervalIntegral.integral_congr (μ:=volume) (a:=(0:ℝ)) (b:=2) (g:=fun _ => massCap l)
      (fun x hx => hlow x (by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤2)] using hx))
    simpa using he
  have hlowJ : (∫ x in (0:ℝ)..2, g x*L x) ≤ 2*massCap l*log (3/2) := by
    have he := intervalIntegral.integral_mono_on (a:=(0:ℝ)) (b:=2) (g:=fun _ => massCap l*log (3/2))
      (by norm_num) (hLI le_rfl (by norm_num)) intervalIntegrable_const (fun x hx => by
        rw [hlow _ hx]
        apply mul_le_mul_of_nonneg_left _ hcap
        unfold L
        apply log_le_log (by linarith [hx.1])
        linarith [hx.2])
    simpa [mul_assoc,mul_left_comm,mul_comm] using he
  have htrunc : ∀ᶠ R : ℝ in atTop,
      (∫ x in (0:ℝ)..R, g x) ≤ 2*massCap l+fullIntegral l T ∧
      (∫ x in (0:ℝ)..R, g x*L x) ≤ 2*massCap l*log (3/2)+fullLogIntegral l T := by
    filter_upwards [eventually_ge_atTop (max 2 (crossing l+2))] with R hR
    have hR2 := (le_max_left _ _).trans hR
    have hb : crossing l ≤ R-2 := by linarith [(le_max_right _ _).trans hR]
    have ht := truncated h hb
    have hi : (∫ x in (2:ℝ)..R, g x) = ∫ x in (0:ℝ)..(R-2), envelope l T x := by
      calc
        _ = ∫ x in (2:ℝ)..R, envelope l T (x-2) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le hR2] at hx
          exact hhigh x hx.1
        _ = _ := by simpa using intervalIntegral.integral_comp_sub_right (envelope l T) 2 (a:=2) (b:=R)
    have hj : (∫ x in (2:ℝ)..R, g x*L x) = ∫ x in (0:ℝ)..(R-2), envelope l T x*logShift x := by
      calc
        _ = ∫ x in (2:ℝ)..R, envelope l T (x-2)*logShift (x-2) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le hR2] at hx
          simp [hhigh _ hx.1,L,logShift]
        _ = _ := by simpa using intervalIntegral.integral_comp_sub_right (fun x => envelope l T x*logShift x) 2 (a:=2) (b:=R)
    rw [←intervalIntegral.integral_add_adjacent_intervals (hgI 0 2) (hgI 2 R),hlowI,hi,
      ←intervalIntegral.integral_add_adjacent_intervals (hLI (a:=0) (b:=2) le_rfl (by norm_num))
        (hLI (by norm_num : (0:ℝ)≤2) hR2),hj]
    exact ⟨add_le_add le_rfl ht.1,add_le_add hlowJ ht.2⟩
  obtain ⟨hi,hI⟩ := half_of_bounded _ (fun x _ => hg0 x) (fun R _ => hgI 0 R) (htrunc.mono fun _ h => h.1)
  obtain ⟨hj,hJ⟩ := half_of_bounded _ (fun x hx => mul_nonneg (hg0 x) (hL0 x hx))
    (fun R hR => hLI le_rfl hR) (htrunc.mono fun _ h => h.2)
  refine ⟨LowerSwitchedProofMellinMoments.integrable_abs hi,LowerSwitchedProofMellinMoments.integrable_abs hj,?_,?_⟩
  · change (∫ v : ℝ, g |v|) ≤ _
    rw [integral_comp_abs (f:=g)]
    linarith
  · change (∫ v : ℝ, g |v| * L |v|) ≤ _
    rw [integral_comp_abs (f:=fun x => g x*L x)]
    linarith

end
end ChenSections.LowerSwitchedProofMajorantShift
