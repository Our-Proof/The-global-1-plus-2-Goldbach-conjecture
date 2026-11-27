import ChenSections.SharedWindowsLongAtomic
import ChenSections.UpperSupportProofAbel

namespace ChenSections.LongWindows

open Set Finset Real ChenSections.UpperSupportProof
noncomputable section

private theorem finite_moment (x c : ℝ) (hx : x ≤ c) :
    atomicMoment (range ⌈c⌉₊) (fun n : ℕ => (n:ℝ)) ArithmeticFunction.vonMangoldt x =
      integratedPsi x := by
  rw [integratedPsi_as_ramps x c hx, atomicMoment]
  exact sum_congr rfl fun i hi => mul_comm _ _

private theorem action_congr {a b : ℝ} (hab : a ≤ b) (slope curvature p q : ℝ → ℝ)
    (h : EqOn p q (Set.Icc a b)) :
    momentAction a b slope curvature p = momentAction a b slope curvature q := by
  have hi : (∫ x in a..b, p x * curvature x) = ∫ x in a..b, q x * curvature x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact congrArg (fun y : ℝ => y*curvature x) (h hx)
  unfold momentAction
  rw [hi,h ⟨le_rfl,hab⟩,h ⟨hab,le_rfl⟩]

theorem psi_compact_two_piece {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (constant : ℝ)
    {f g df dg ddf ddg : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (df x) x)
    (hdf : ∀ x ∈ Set.Icc a b, HasDerivAt df (ddf x) x) (hddf : ContinuousOn ddf (Set.Icc a b))
    (hg : ∀ x ∈ Set.Icc b c, HasDerivAt g (dg x) x)
    (hdg : ∀ x ∈ Set.Icc b c, HasDerivAt dg (ddg x) x) (hddg : ContinuousOn ddg (Set.Icc b c))
    (hA : f a = 0) (hB : f b = g b) (hC : g c = 0) :
    (∑ n ∈ range ⌈c⌉₊, ArithmeticFunction.vonMangoldt n * twoPiece a b c f g (n:ℝ)) =
      (∫ x in a..b, f x) + (∫ x in b..c, g x) + momentAction a b df ddf (integratedError constant) +
      momentAction b c dg ddg (integratedError constant) := by
  let E := fun x => atomicMoment (range ⌈c⌉₊) (fun n : ℕ => (n:ℝ)) ArithmeticFunction.vonMangoldt x -
    quadraticMoment (-log (2*Real.pi)) constant x
  have he (x : ℝ) (hx : x ≤ c) : E x = integratedError constant x := by
    dsimp [E, integratedError, quadraticMoment]
    rw [finite_moment x c hx]
    ring
  have h := compact_two_piece (range ⌈c⌉₊) (fun n : ℕ => (n:ℝ)) ArithmeticFunction.vonMangoldt
    hab hbc (-log (2*Real.pi)) constant hf hdf hddf hg hdg hddg hA hB hC
  change _ = _ + momentAction a b df ddf E + momentAction b c dg ddg E at h
  rwa [action_congr hab df ddf E _ (fun x hx => he x (hx.2.trans hbc)),
    action_congr hbc dg ddg E _ (fun x hx => he x hx.2)] at h

theorem prime_le_compact_mangoldt (s : Finset ℕ) {a b c : ℝ} {f g : ℝ → ℝ}
    (hs : ∀ p ∈ s, p.Prime ∧ (p:ℝ) < c)
    (hfg : ∀ n : ℕ, 0 ≤ twoPiece a b c f g n) :
    (∑ p ∈ s, log p * twoPiece a b c f g p) ≤
      ∑ n ∈ range ⌈c⌉₊, ArithmeticFunction.vonMangoldt n * twoPiece a b c f g n := by
  calc
    _ = ∑ n ∈ s, ArithmeticFunction.vonMangoldt n * twoPiece a b c f g n := by
      apply sum_congr rfl; intro n hn
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hs n hn).1]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (Nat.lt_ceil.mpr (hs n hn).2))
      (fun n hn _ => mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (hfg n))

end
end ChenSections.LongWindows
