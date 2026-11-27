import ChenSections.LowerSwitchedProofOuterSpecification
import Mathlib.Tactic

/-! Verification of integer quadrature witnesses. All four checks reduce
natural-number arithmetic in the Lean kernel. -/

namespace ChenSections.LowerSwitchedProofOuterChecks

open LowerSwitchedProofOuterData
open scoped BigOperators

private abbrev stepValid (k : ℕ) : Prop :=
  lowerPower (k+1)*scale ≤ lowerPower k*969233234475 ∧
  upperPower k*969233234477 ≤ upperPower (k+1)*scale

private abbrev powerChunk (lo len : ℕ) := (List.range len).all (fun k => decide (stepValid (lo+k))) = true

private theorem power_from_chunk (lo len i : ℕ) (hl : lo ≤ i) (hu : i < lo+len) (hc : powerChunk lo len) :
    stepValid i := by
  have hm : i-lo ∈ List.range len := List.mem_range.mpr (by omega)
  have hh := of_decide_eq_true ((List.all_eq_true.mp hc) _ hm)
  rwa [show lo+(i-lo)=i by omega] at hh

set_option maxRecDepth 65536 in
private theorem pow_chunk_0 : powerChunk 0 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_64 : powerChunk 64 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_128 : powerChunk 128 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_192 : powerChunk 192 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_256 : powerChunk 256 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_320 : powerChunk 320 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_384 : powerChunk 384 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_448 : powerChunk 448 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_512 : powerChunk 512 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_576 : powerChunk 576 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_640 : powerChunk 640 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_704 : powerChunk 704 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_768 : powerChunk 768 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_832 : powerChunk 832 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_896 : powerChunk 896 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_960 : powerChunk 960 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1024 : powerChunk 1024 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1088 : powerChunk 1088 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1152 : powerChunk 1152 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1216 : powerChunk 1216 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1280 : powerChunk 1280 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1344 : powerChunk 1344 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1408 : powerChunk 1408 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1472 : powerChunk 1472 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1536 : powerChunk 1536 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1600 : powerChunk 1600 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1664 : powerChunk 1664 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1728 : powerChunk 1728 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1792 : powerChunk 1792 64 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem pow_chunk_1856 : powerChunk 1856 62 := by decide +kernel


set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem power_bounds : lowerPower 0 = scale ∧ upperPower 0 = scale ∧
    ∀ k ∈ Finset.range 1918, lowerPower (k+1)*scale ≤ lowerPower k*969233234475 ∧
      upperPower k*969233234477 ≤ upperPower (k+1)*scale := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro k hk
  have hmax := Finset.mem_range.mp hk
  by_cases h0 : k < 64
  · exact power_from_chunk 0 64 k (by omega) (by omega) pow_chunk_0
  by_cases h64 : k < 128
  · exact power_from_chunk 64 64 k (by omega) (by omega) pow_chunk_64
  by_cases h128 : k < 192
  · exact power_from_chunk 128 64 k (by omega) (by omega) pow_chunk_128
  by_cases h192 : k < 256
  · exact power_from_chunk 192 64 k (by omega) (by omega) pow_chunk_192
  by_cases h256 : k < 320
  · exact power_from_chunk 256 64 k (by omega) (by omega) pow_chunk_256
  by_cases h320 : k < 384
  · exact power_from_chunk 320 64 k (by omega) (by omega) pow_chunk_320
  by_cases h384 : k < 448
  · exact power_from_chunk 384 64 k (by omega) (by omega) pow_chunk_384
  by_cases h448 : k < 512
  · exact power_from_chunk 448 64 k (by omega) (by omega) pow_chunk_448
  by_cases h512 : k < 576
  · exact power_from_chunk 512 64 k (by omega) (by omega) pow_chunk_512
  by_cases h576 : k < 640
  · exact power_from_chunk 576 64 k (by omega) (by omega) pow_chunk_576
  by_cases h640 : k < 704
  · exact power_from_chunk 640 64 k (by omega) (by omega) pow_chunk_640
  by_cases h704 : k < 768
  · exact power_from_chunk 704 64 k (by omega) (by omega) pow_chunk_704
  by_cases h768 : k < 832
  · exact power_from_chunk 768 64 k (by omega) (by omega) pow_chunk_768
  by_cases h832 : k < 896
  · exact power_from_chunk 832 64 k (by omega) (by omega) pow_chunk_832
  by_cases h896 : k < 960
  · exact power_from_chunk 896 64 k (by omega) (by omega) pow_chunk_896
  by_cases h960 : k < 1024
  · exact power_from_chunk 960 64 k (by omega) (by omega) pow_chunk_960
  by_cases h1024 : k < 1088
  · exact power_from_chunk 1024 64 k (by omega) (by omega) pow_chunk_1024
  by_cases h1088 : k < 1152
  · exact power_from_chunk 1088 64 k (by omega) (by omega) pow_chunk_1088
  by_cases h1152 : k < 1216
  · exact power_from_chunk 1152 64 k (by omega) (by omega) pow_chunk_1152
  by_cases h1216 : k < 1280
  · exact power_from_chunk 1216 64 k (by omega) (by omega) pow_chunk_1216
  by_cases h1280 : k < 1344
  · exact power_from_chunk 1280 64 k (by omega) (by omega) pow_chunk_1280
  by_cases h1344 : k < 1408
  · exact power_from_chunk 1344 64 k (by omega) (by omega) pow_chunk_1344
  by_cases h1408 : k < 1472
  · exact power_from_chunk 1408 64 k (by omega) (by omega) pow_chunk_1408
  by_cases h1472 : k < 1536
  · exact power_from_chunk 1472 64 k (by omega) (by omega) pow_chunk_1472
  by_cases h1536 : k < 1600
  · exact power_from_chunk 1536 64 k (by omega) (by omega) pow_chunk_1536
  by_cases h1600 : k < 1664
  · exact power_from_chunk 1600 64 k (by omega) (by omega) pow_chunk_1600
  by_cases h1664 : k < 1728
  · exact power_from_chunk 1664 64 k (by omega) (by omega) pow_chunk_1664
  by_cases h1728 : k < 1792
  · exact power_from_chunk 1728 64 k (by omega) (by omega) pow_chunk_1728
  by_cases h1792 : k < 1856
  · exact power_from_chunk 1792 64 k (by omega) (by omega) pow_chunk_1792
  by_cases h1856 : k < 1918
  · exact power_from_chunk 1856 62 k (by omega) (by omega) pow_chunk_1856
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem threshold_bounds : threshold 0 = 59*scale ∧ edge 0 = 59 ∧
    (∀ i ∈ Finset.range 274, threshold i*103178 ≤ threshold (i+1)*100000 ∧ edge i < edge (i+1)) ∧
    (∀ i ∈ Finset.range 275, threshold i ≤ edge i*scale) := by
  have h₁ : (List.range 274).all (fun i => decide (threshold i*103178 ≤ threshold (i+1)*100000 ∧
      edge i < edge (i+1))) = true := by decide +kernel
  have h₂ : (List.range 275).all (fun i => decide (threshold i ≤ edge i*scale)) = true := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,fun i hi =>
    of_decide_eq_true ((List.all_eq_true.mp h₁) i (by simpa using hi)),fun i hi =>
    of_decide_eq_true ((List.all_eq_true.mp h₂) i (by simpa using hi))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem integration_bounds : ∀ j ∈ Finset.range 274, positiveTerms upperPower upperPower j ≤
    108360*densityMass j + negativeTerms lowerPower lowerPower j := by
  have h : (List.range 274).all (fun j => decide (positiveTerms upperPower upperPower j ≤
      108360*densityMass j + negativeTerms lowerPower lowerPower j)) = true := by decide +kernel
  intro j hj
  exact of_decide_eq_true ((List.all_eq_true.mp h) j (by simpa using hj))

private def rowValue (i : ℕ) : ℕ := ∑ j ∈ Finset.range 274, densityMass j * envelopeNumerator (274-i-j)

-- Each fixed-size group is kernel-normalized independently.
private abbrev checked (lo len : ℕ) : Prop := (List.range len).all (fun k =>
  decide (rowValue (lo+k) = rowWitness (lo+k))) = true

private theorem row_from_chunk (lo len i : ℕ) (hl : lo ≤ i) (hu : i < lo+len) (hc : checked lo len) :
    rowValue i = rowWitness i := by
  have hm : i-lo ∈ List.range len := List.mem_range.mpr (by omega)
  have hh := of_decide_eq_true ((List.all_eq_true.mp hc) _ hm)
  rwa [show lo+(i-lo)=i by omega] at hh

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_0 : checked 0 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_8 : checked 8 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_16 : checked 16 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_24 : checked 24 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_32 : checked 32 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_40 : checked 40 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_48 : checked 48 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_56 : checked 56 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_64 : checked 64 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_72 : checked 72 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_80 : checked 80 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_88 : checked 88 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_96 : checked 96 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_104 : checked 104 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_112 : checked 112 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_120 : checked 120 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_128 : checked 128 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_136 : checked 136 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_144 : checked 144 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_152 : checked 152 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_160 : checked 160 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_168 : checked 168 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_176 : checked 176 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_184 : checked 184 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_192 : checked 192 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_200 : checked 200 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_208 : checked 208 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_216 : checked 216 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_224 : checked 224 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_232 : checked 232 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_240 : checked 240 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_248 : checked 248 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_256 : checked 256 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_264 : checked 264 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem row_chunk_272 : checked 272 2 := by decide +kernel

private theorem row_values (i : ℕ) (hi : i < 274) : rowValue i = rowWitness i := by
  by_cases hi0 : i < 8
  · exact row_from_chunk 0 8 i (by omega) (by omega) row_chunk_0
  by_cases hi8 : i < 16
  · exact row_from_chunk 8 8 i (by omega) (by omega) row_chunk_8
  by_cases hi16 : i < 24
  · exact row_from_chunk 16 8 i (by omega) (by omega) row_chunk_16
  by_cases hi24 : i < 32
  · exact row_from_chunk 24 8 i (by omega) (by omega) row_chunk_24
  by_cases hi32 : i < 40
  · exact row_from_chunk 32 8 i (by omega) (by omega) row_chunk_32
  by_cases hi40 : i < 48
  · exact row_from_chunk 40 8 i (by omega) (by omega) row_chunk_40
  by_cases hi48 : i < 56
  · exact row_from_chunk 48 8 i (by omega) (by omega) row_chunk_48
  by_cases hi56 : i < 64
  · exact row_from_chunk 56 8 i (by omega) (by omega) row_chunk_56
  by_cases hi64 : i < 72
  · exact row_from_chunk 64 8 i (by omega) (by omega) row_chunk_64
  by_cases hi72 : i < 80
  · exact row_from_chunk 72 8 i (by omega) (by omega) row_chunk_72
  by_cases hi80 : i < 88
  · exact row_from_chunk 80 8 i (by omega) (by omega) row_chunk_80
  by_cases hi88 : i < 96
  · exact row_from_chunk 88 8 i (by omega) (by omega) row_chunk_88
  by_cases hi96 : i < 104
  · exact row_from_chunk 96 8 i (by omega) (by omega) row_chunk_96
  by_cases hi104 : i < 112
  · exact row_from_chunk 104 8 i (by omega) (by omega) row_chunk_104
  by_cases hi112 : i < 120
  · exact row_from_chunk 112 8 i (by omega) (by omega) row_chunk_112
  by_cases hi120 : i < 128
  · exact row_from_chunk 120 8 i (by omega) (by omega) row_chunk_120
  by_cases hi128 : i < 136
  · exact row_from_chunk 128 8 i (by omega) (by omega) row_chunk_128
  by_cases hi136 : i < 144
  · exact row_from_chunk 136 8 i (by omega) (by omega) row_chunk_136
  by_cases hi144 : i < 152
  · exact row_from_chunk 144 8 i (by omega) (by omega) row_chunk_144
  by_cases hi152 : i < 160
  · exact row_from_chunk 152 8 i (by omega) (by omega) row_chunk_152
  by_cases hi160 : i < 168
  · exact row_from_chunk 160 8 i (by omega) (by omega) row_chunk_160
  by_cases hi168 : i < 176
  · exact row_from_chunk 168 8 i (by omega) (by omega) row_chunk_168
  by_cases hi176 : i < 184
  · exact row_from_chunk 176 8 i (by omega) (by omega) row_chunk_176
  by_cases hi184 : i < 192
  · exact row_from_chunk 184 8 i (by omega) (by omega) row_chunk_184
  by_cases hi192 : i < 200
  · exact row_from_chunk 192 8 i (by omega) (by omega) row_chunk_192
  by_cases hi200 : i < 208
  · exact row_from_chunk 200 8 i (by omega) (by omega) row_chunk_200
  by_cases hi208 : i < 216
  · exact row_from_chunk 208 8 i (by omega) (by omega) row_chunk_208
  by_cases hi216 : i < 224
  · exact row_from_chunk 216 8 i (by omega) (by omega) row_chunk_216
  by_cases hi224 : i < 232
  · exact row_from_chunk 224 8 i (by omega) (by omega) row_chunk_224
  by_cases hi232 : i < 240
  · exact row_from_chunk 232 8 i (by omega) (by omega) row_chunk_232
  by_cases hi240 : i < 248
  · exact row_from_chunk 240 8 i (by omega) (by omega) row_chunk_240
  by_cases hi248 : i < 256
  · exact row_from_chunk 248 8 i (by omega) (by omega) row_chunk_248
  by_cases hi256 : i < 264
  · exact row_from_chunk 256 8 i (by omega) (by omega) row_chunk_256
  by_cases hi264 : i < 272
  · exact row_from_chunk 264 8 i (by omega) (by omega) row_chunk_264
  by_cases hi272 : i < 274
  · exact row_from_chunk 272 2 i (by omega) (by omega) row_chunk_272
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem total_bound : 129*16*100000000*rectangleTotal < 16133400*486*scale^3 := by
  have h : 129*16*100000000*(∑ i ∈ Finset.range 274, primeMass i*rowWitness i) <
      16133400*486*scale^3 := by decide +kernel
  have he : rectangleTotal = ∑ i ∈ Finset.range 274, primeMass i*rowWitness i := by
    unfold rectangleTotal
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg _ (row_values i (Finset.mem_range.mp hi))
  rwa [he]

instance : VerifiedGrid := ⟨power_bounds,threshold_bounds,integration_bounds,total_bound⟩

end ChenSections.LowerSwitchedProofOuterChecks
