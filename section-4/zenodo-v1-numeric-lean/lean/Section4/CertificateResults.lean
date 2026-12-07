import Section4.CertificateData

/-! These are KERNEL-CHECKED properties of the concrete recorded data.
No `native_decide`, external oracle, or assumed certificate fact is used. -/
namespace Section4
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

 theorem endpointScale_pos : 0 < endpointScale := by decide
 theorem valueScale_pos : 0 < valueScale := by decide

/-- All 104 source runs form one contiguous chain of 2,019 nonempty cells,
with a positive difference of the four PRINTED terms on every cell. -/
theorem paper_chain_checked :
    checkChain paperCells (43 * endpointScale) (4600 * endpointScale) = true := by
  decide

theorem paper_cell_count : paperCells.length = 2019 := by decide

def quadraticCell (c : Cell) : Bool := decide (c.hi ≤ 106 * endpointScale)

theorem quadratic_cell_count : (paperCells.filter quadraticCell).length = 1295 := by decide

theorem linear_cell_count : (paperCells.filter (fun c => !quadraticCell c)).length = 724 := by
  decide

/-- The conservative minimum reported in the paper, in units of 10^-9. -/
theorem every_printed_margin_at_least :
    paperCells.all (fun c => decide (11896 ≤ c.margin)) = true := by decide

theorem minimum_is_attained :
    paperCells.any (fun c => decide (c.margin = 11896)) = true := by decide

theorem linear_printed_margin_at_least :
    (paperCells.filter (fun c => !quadraticCell c)).all
      (fun c => decide (295718 ≤ c.margin)) = true := by decide

/-- The interval theorem is over all real logarithms, not a finite sample. -/
theorem paper_covers_real (L : ℝ) (hlo : 43 ≤ L) (hhi : L ≤ 4600) :
    ∃ c ∈ paperCells, c.Contains ((endpointScale : ℝ) * L) ∧ 0 < c.margin := by
  have hs : (0 : ℝ) < endpointScale := by exact_mod_cast endpointScale_pos
  apply checkChain_covers paperCells (43 * endpointScale) (4600 * endpointScale)
    paper_chain_checked (by decide) ((endpointScale : ℝ) * L)
  · push_cast
    nlinarith
  · push_cast
    nlinarith

end Section4
