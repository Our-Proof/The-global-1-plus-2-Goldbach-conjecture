import ChenSections.SharedWindowsPowerCorrection
import ChenSections.SharedWindowsPowerWeil
import ChenSections.DirichletGammaIntegralSwitched
import ChenSections.LowerSwitchedProofLong

namespace ChenSections.LongWindowsPower
open LowerSwitchedProofShort LowerSwitchedProofFourierTest DirichletWindowFormula
  Zeta23 Zeta23.ThmE LowerSwitchedProofProjection LowerSwitchedProofCharacters
  LowerSwitchedProofLong PrimitiveCharacters
noncomputable section

private theorem restore_prime {q N : ℕ} (χ : DirichletCharacter ℂ q) (l τ : ℝ)
    (he : (∑' n : ℕ, primeTerm (fun m => χ (m:ZMod q)) (test l τ) n) = mangoldtColumn N χ l τ) :
    ‖longColumn N χ l τ‖ ≤ ‖literatureRHSchi (parity χ) q (coeff χ) (test l τ)‖ +
      ‖spectralArch (parity χ) q (test l τ)‖ + ‖mangoldtColumn N χ l τ - longColumn N χ l τ‖ := by
  have hz : literatureRHSchi (parity χ) q (coeff χ) (test l τ) =
      -mangoldtColumn N χ l τ + spectralArch (parity χ) q (test l τ) := by
    change -(∑' n : ℕ, primeTerm (fun m => χ (m:ZMod q)) (test l τ) n) +
      spectralArch (parity χ) q (test l τ) = _
    rw [he]
  have hM : ‖mangoldtColumn N χ l τ‖ ≤
      ‖literatureRHSchi (parity χ) q (coeff χ) (test l τ)‖+‖spectralArch (parity χ) q (test l τ)‖ := by
    rw [hz]
    calc
      _ = ‖spectralArch (parity χ) q (test l τ) -
          (-mangoldtColumn N χ l τ+spectralArch (parity χ) q (test l τ))‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hl := norm_sub_le (mangoldtColumn N χ l τ) (mangoldtColumn N χ l τ-longColumn N χ l τ)
  rw [sub_sub_cancel] at hl
  exact hl.trans (add_le_add hM le_rfl)

theorem restored_windows {q N : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ)
    (hN : 0<N) (hL : 325/8≤Real.log N) :
    ‖longColumn N χ (65/16) τ‖ ≤ ‖literatureRHSchi (parity χ) q (coeff χ) (test (65/16) τ)‖ + 0.46576 ∧
    ‖longColumn N χ 9 τ‖ ≤ ‖literatureRHSchi (parity χ) q (coeff χ) (test 9 τ)‖ + 0.360635 := by
  obtain ⟨he,hf⟩ := weil_prime_windows χ τ hN (by linarith)
  obtain ⟨a,b⟩ := DirichletGammaIntegral.switched_spectralArch_numerics τ (parity_le_one' χ) q
  exact ⟨(restore_prime χ _ _ he).trans (by linarith only [a,first_power_correction N χ τ]),
    (restore_prime χ _ _ hf).trans (by linarith only [b,second_power_correction N χ τ])⟩

theorem modulus_above_one {N : ℕ} {f : Finset ℕ} (hf : f ∈ ((sievePrimes N).powerset.erase ∅)) :
    1 < modulus f := by
  have hs := Finset.mem_powerset.mp (Finset.mem_erase.mp hf).2
  have hpos : 0 < modulus f := Finset.prod_pos (fun p hp => (small_prime (hs hp)).1.pos)
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hf).1
  exact (small_prime (hs hp)).1.one_lt.trans_le (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hp))

end
end ChenSections.LongWindowsPower
