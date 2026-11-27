"""Small source-compatible fixes for Zeta23 on Mathlib 4.35.0."""
from pathlib import Path


def replace(relative_path, original, revised, count=1):
    path = Path("Zeta23") / relative_path
    source = path.read_text(encoding="utf-8")
    if source.count(original) != count:
        raise ValueError(f"Unexpected source in {path}: {original!r}")
    path.write_text(source.replace(original, revised), encoding="utf-8")


replace("FromPNTPlus/ResidueCalcOnRectangles.lean", "import Zeta23.FromPNTPlus.Tactic.AdditiveCombination",
        "import Mathlib.Tactic.Abel")
replace("FromPNTPlus/ResidueCalcOnRectangles.lean",
        "  additive_combination h₁ + h₂ + h₃ + h₄ + h₅ + h₆ + h₇ + h₈",
        """  have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h₁ h₂)
    (congrArg₂ (· + ·) h₃ h₄)) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h₅ h₆)
    (congrArg₂ (· + ·) h₇ h₈))
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr hsum using 1 <;> abel""")
replace("FromPNTPlus/EulerMaclaurin.lean", "public import Mathlib.NumberTheory.AbelSummation",
        "public import Mathlib.NumberTheory.AbelSummation\npublic import Mathlib.MeasureTheory.Function.Floor")
replace("FromPNTPlus/EulerMaclaurin.lean", "  unfold B1\n  fun_prop",
        """  unfold B1
  exact (measurable_id.sub ((measurable_of_countable fun n : ℕ => (n : ℝ)).comp Nat.measurable_floor)
    |>.sub measurable_const).aestronglyMeasurable""")
replace("FromPNTPlus/StrongPNTPrefix.lean", "(R + r) ^ 2 / (R - r) ^ 3 := by field_simp; ring",
        """(R + r) ^ 2 / (R - r) ^ 3 := by
    have hsub : R - r ≠ 0 := by linarith
    rw [show R - (R + r) / 2 = (R-r)/2 by ring,
      show (R + r) / 2 - r = (R-r)/2 by ring]
    field_simp [hsub]
    ring""")
replace("FromPNTPlus/StrongPNTPrefix.lean", "apply Finset.prod_le_prod\n", "apply Finset.prod_le_prod₀\n", count=2)
replace("WeilEF/GammaRBracket.lean",
        "  rw [hfun, logDeriv_mul s hpow_ne (by exact hGne) hdiff_pow hdiff_G,\n    logDeriv_comp (g := fun s : ℂ => s / 2) (x := s) hΓdiff hhalf, ← Complex.digamma_def]",
        """  have hsplit := logDeriv_mul s hpow_ne hGne hdiff_pow hdiff_G
  simp only [Pi.mul_def] at hsplit
  rw [hfun, hsplit, logDeriv_comp (g := fun s : ℂ => s / 2) (x := s) hΓdiff hhalf,
    ← Complex.digamma_def]""")
replace("RvM/GammaSide.lean",
        "  rw [e, logDeriv_mul (f := fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) (g := fun s : ℂ => Complex.Gamma (s / 2)) s hf hg hdf hdg]",
        """  have hsplit := logDeriv_mul s hf hg hdf hdg
  simp only [Pi.mul_def] at hsplit
  rw [e, hsplit]""")
replace("ThmE/GammaSideChi.lean",
        "  rw [e, logDeriv_mul (f := fun s : ℂ => (q : ℂ) ^ (s / 2))\n    (g := fun s : ℂ => Complex.Gammaℝ (s + κ)) s hf hg hdf hdg]",
        """  have hsplit := logDeriv_mul s hf hg hdf hdg
  simp only [Pi.mul_def] at hsplit
  rw [e, hsplit]""")
replace("GammaFacts/IntMu.lean", "(Real.continuousAt_log (by positivity)).comp\n      (continuousAt_id.div_const _)",
        """(Real.continuousAt_log (show τ / (2 * Real.pi) ≠ 0 from div_ne_zero hτ0.ne' (by positivity))).comp
      (f := fun x : ℝ => x / (2 * Real.pi))
      (show ContinuousAt (fun x : ℝ => x / (2 * Real.pi)) τ from continuousAt_id.div_const _)""", count=4)
replace("Analytic/RectangleLogDeriv.lean", """          rw [e1, logDeriv_mul (f := fun s : ℂ => (s - q) ^ analyticOrderNatAt f q) (g := h) s
            (pow_ne_zero _ hsq) hhs (by fun_prop) hhas.differentiableAt]""", """          have hprod := logDeriv_mul (f := fun s : ℂ => (s - q) ^ analyticOrderNatAt f q) (g := h) s
            (pow_ne_zero _ hsq) hhs (by fun_prop) hhas.differentiableAt
          simp only [Pi.mul_def] at hprod
          rw [e1, hprod]""")
replace("Analytic/RectangleLogDeriv.lean", """          rw [hF, logDeriv_mul (f := fun s : ℂ => (s - q) ^ m q) (g := f) s
            (pow_ne_zero _ hsq') hfs (by fun_prop) hfd]""", """          have hprod := logDeriv_mul (f := fun s : ℂ => (s - q) ^ m q) (g := f) s
            (pow_ne_zero _ hsq') hfs (by fun_prop) hfd
          simp only [Pi.mul_def] at hprod
          rw [hF, hprod]""")
replace("WeilEF/Landau.lean", """  rw [logDeriv_prod (f := fun ρ w => (w - ρ) ^ m ρ)
    (fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hz ρ hρ))) (fun ρ _ => by fun_prop)]""", """  have hprod := logDeriv_prod (f := fun ρ (w : ℂ) => (w - ρ) ^ m ρ)
    (fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hz ρ hρ))) (fun ρ _ => by fun_prop)
  have hfun : (∏ ρ ∈ s, (fun w : ℂ => (w - ρ) ^ m ρ)) =
      (fun w : ℂ => ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
    funext w
    rw [Finset.prod_apply]
  rw [← hfun, hprod]""")
replace("WeilEF/Landau.lean", "refine Finset.prod_le_prod (", "refine Finset.prod_le_prod₀ (")
replace("WeilEF/Landau.lean", "refine Finset.prod_le_one (", "refine Finset.prod_le_one₀ (")
replace("ThmE/CountByIntegralChi.lean", """  rw [logDeriv_mul (f := fun s : ℂ => (q : ℂ) ^ (s / 2)) (g := completedLFunction χ) s
    (qpow_ne_zero s) hΛ (differentiable_qpow s) (differentiable_completedLFunction hχ1 s), logDeriv_qpow]""",
        """  have hprod := logDeriv_mul (f := fun s : ℂ => (q : ℂ) ^ (s / 2)) (g := completedLFunction χ) s
    (qpow_ne_zero s) hΛ (differentiable_qpow s) (differentiable_completedLFunction hχ1 s)
  simp only [Pi.mul_def] at hprod
  rw [hprod, logDeriv_qpow]""")
replace("ThmE/CountByIntegralChi.lean", """  rw [e1, logDeriv_mul (f := fun z => (q : ℂ) ^ (z / 2) * gammaFactor χ z) (g := χ.LFunction) s
    hAne hL hA ((differentiable_LFunction hχ1) s), add_comm]""", """  have hprod := logDeriv_mul (f := fun z => (q : ℂ) ^ (z / 2) * gammaFactor χ z) (g := χ.LFunction) s
    hAne hL hA ((differentiable_LFunction hχ1) s)
  simp only [Pi.mul_def] at hprod
  rw [e1, hprod, add_comm]""")
replace("ThmE/IntMuChi.lean", "(Real.continuousAt_log (by positivity)).comp\n      (continuousAt_id.div_const _)",
        """(Real.continuousAt_log (show τ / (2 * Real.pi) ≠ 0 from div_ne_zero hτ0.ne' (by positivity))).comp
      (f := fun x : ℝ => x / (2 * Real.pi))
      (show ContinuousAt (fun x : ℝ => x / (2 * Real.pi)) τ from continuousAt_id.div_const _)""", count=2)

# The Hadamard dependency uses the same PrimeNumberTheoremAnd declarations.
# Resolve their names through the pinned shared sources when both are imported.
shared_pnt_modules = (
    "Auxiliary",
    "EulerMaclaurin",
    "Fourier",
    "Mathlib.Analysis.SpecialFunctions.Log.Basic",
    "Rectangle",
    "ResidueCalcOnRectangles",
    "Sobolev",
    "ZetaBounds",
    "ZetaConj",
)
for module in shared_pnt_modules:
    path = Path("Zeta23/FromPNTPlus") / (module.replace(".", "/") + ".lean")
    path.write_text(
        "/- Compatibility import for the pinned PrimeNumberTheoremAnd sources. -/\n"
        f"module\n\npublic import PrimeNumberTheoremAnd.{module}\n",
        encoding="utf-8",
    )

replace("FromPNTPlus/StrongPNTPrefix.lean", "AnalyticOn.norm_le_of_norm_le_on_sphere",
        "Zeta23.PNTCompat.norm_le_of_norm_le_on_sphere", count=2)
replace("WeilEF/Landau.lean", "AnalyticOn.norm_le_of_norm_le_on_sphere",
        "Zeta23.PNTCompat.norm_le_of_norm_le_on_sphere")
