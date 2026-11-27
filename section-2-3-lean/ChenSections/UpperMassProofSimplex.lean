import ChenSections.UpperMassProofRecurrence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The open simplex used in the paper gives exactly the geometric term
computed on the weakly ordered simplex. -/

namespace ChenSections.UpperMassProof

noncomputable section
open MeasureTheory Set
open scoped ENNReal

private theorem ae_coordinates_ne {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    ∀ᵐ x : Fin d → ℝ, x i ≠ x j := by
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun x => x i - x j
    map_add' := by intro x y; simp only [Pi.add_apply]; ring
    map_smul' := by intro c x; simp [mul_sub] }
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro heq
    have hmem : Pi.single i (1:ℝ) ∈ LinearMap.ker L := by rw [heq]; trivial
    change L (Pi.single i (1:ℝ)) = 0 at hmem
    simp [L,Pi.single_eq_of_ne hij.symm] at hmem
  have hzero := Measure.addHaar_submodule (volume : Measure (Fin d → ℝ)) (LinearMap.ker L) hker
  rw [ae_iff]
  have hsets : {x : Fin d → ℝ | ¬ x i ≠ x j} = (LinearMap.ker L : Set (Fin d → ℝ)) := by
    ext x
    change (¬ x i ≠ x j) ↔ x i - x j = 0
    simp [sub_eq_zero]
  rwa [hsets]

def openSimplex (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {x | StrictAnti x ∧ (∀ i, 0 < x i) ∧ (∀ i, x i < 1)}

theorem openSimplex_ae_ordered (n : ℕ) :
    openSimplex n =ᵐ[(volume : Measure (Fin (n+1) → ℝ))] orderedSimplex n := by
  have hpair (i j : Fin (n+1)) : ∀ᵐ x : Fin (n+1) → ℝ, i < j → x j ≠ x i := by
    by_cases h : i < j
    · filter_upwards [ae_coordinates_ne j i (ne_of_gt h)] with x hx using fun _ => hx
    · exact ae_of_all _ (fun _ h' => (h h').elim)
  have h1 (i : Fin (n+1)) : ∀ᵐ x : Fin (n+1) → ℝ, x i ≠ 1 :=
    Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) i 1
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hpair i)),ae_all_iff.mpr h1]
    with x hne hone
  exact propext ⟨fun h => ⟨h.1.antitone,h.2.1,fun i => (h.2.2 i).le⟩,
    fun h => ⟨fun i j hij => lt_of_le_of_ne (h.1 hij.le) (hne i j hij),
      h.2.1,fun i => lt_of_le_of_ne (h.2.2 i) (hone i)⟩⟩

theorem geometricTerm_openSimplex (n : ℕ) (s : ℝ) :
    geometricTerm n s = ∫⁻ x in firstRejection n s ∩ openSimplex n, prefixKernel x := by
  unfold geometricTerm geometricIntegrand
  rw [lintegral_indicator ((measurable_firstRejection n s).inter (measurable_orderedSimplex n))]
  apply setLIntegral_congr
  filter_upwards [openSimplex_ae_ordered n] with x hx
  exact propext (and_congr_right (fun _ => (Iff.of_eq hx).symm))

end
end ChenSections.UpperMassProof
