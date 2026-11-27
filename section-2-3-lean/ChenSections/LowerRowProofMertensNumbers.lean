import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
namespace ChenSections.LowerRowProof.MertensCert
open Finset

def scale : ℕ := 10^12
def units (p : ℕ) := ∑ k ∈ range 17, scale/((k+2)*p^(k+2))
def trialPrimes := (range 1537).filter Nat.Prime

private def chunk (a k : ℕ) := ∑ i ∈ range k, if (a+i).Prime then units (a+i) else 0
private theorem chunk_add (a b : ℕ) : chunk 0 (a+b) = chunk 0 a + chunk a b := by
  simp only [chunk,Finset.sum_range_add,zero_add]
private theorem chunk0 : chunk 0 32 = 312587127493 := by decide +kernel
private theorem chunk32 : chunk 32 32 = 1640019349 := by decide +kernel
private theorem acc64 : chunk 0 64 = 314227146842 := by
  change chunk 0 (32+32) = _
  rw [chunk_add,chunk0,chunk32]

private theorem chunk64 : chunk 64 32 = 524890049 := by decide +kernel
private theorem acc96 : chunk 0 96 = 314752036891 := by
  change chunk 0 (64+32) = _
  rw [chunk_add,acc64,chunk64]

private theorem chunk96 : chunk 96 32 = 307129299 := by decide +kernel
private theorem acc128 : chunk 0 128 = 315059166190 := by
  change chunk 0 (96+32) = _
  rw [chunk_add,acc96,chunk96]

private theorem chunk128 : chunk 128 32 = 147078630 := by decide +kernel
private theorem acc160 : chunk 0 160 = 315206244820 := by
  change chunk 0 (128+32) = _
  rw [chunk_add,acc128,chunk128]

private theorem chunk160 : chunk 160 32 = 98402869 := by decide +kernel
private theorem acc192 : chunk 0 192 = 315304647689 := by
  change chunk 0 (160+32) = _
  rw [chunk_add,acc160,chunk160]

private theorem chunk192 : chunk 192 32 = 60416415 := by decide +kernel
private theorem acc224 : chunk 0 224 = 315365064104 := by
  change chunk 0 (192+32) = _
  rw [chunk_add,acc192,chunk192]

private theorem chunk224 : chunk 224 32 = 53898553 := by decide +kernel
private theorem acc256 : chunk 0 256 = 315418962657 := by
  change chunk 0 (224+32) = _
  rw [chunk_add,acc224,chunk224]

private theorem chunk256 : chunk 256 32 = 47726092 := by decide +kernel
private theorem acc288 : chunk 0 288 = 315466688749 := by
  change chunk 0 (256+32) = _
  rw [chunk_add,acc256,chunk256]

private theorem chunk288 : chunk 288 32 = 26435429 := by decide +kernel
private theorem acc320 : chunk 0 320 = 315493124178 := by
  change chunk 0 (288+32) = _
  rw [chunk_add,acc288,chunk288]

private theorem chunk320 : chunk 320 32 = 17257635 := by decide +kernel
private theorem acc352 : chunk 0 352 = 315510381813 := by
  change chunk 0 (320+32) = _
  rw [chunk_add,acc320,chunk320]

private theorem chunk352 : chunk 352 32 = 22127693 := by decide +kernel
private theorem acc384 : chunk 0 384 = 315532509506 := by
  change chunk 0 (352+32) = _
  rw [chunk_add,acc352,chunk352]

private theorem chunk384 : chunk 384 32 = 12596123 := by decide +kernel
private theorem acc416 : chunk 0 416 = 315545105629 := by
  change chunk 0 (384+32) = _
  rw [chunk_add,acc384,chunk384]

private theorem chunk416 : chunk 416 32 = 16194769 := by decide +kernel
private theorem acc448 : chunk 0 448 = 315561300398 := by
  change chunk 0 (416+32) = _
  rw [chunk_add,acc416,chunk416]

private theorem chunk448 : chunk 448 32 = 14051472 := by decide +kernel
private theorem acc480 : chunk 0 480 = 315575351870 := by
  change chunk 0 (448+32) = _
  rw [chunk_add,acc448,chunk448]

private theorem chunk480 : chunk 480 32 = 10109875 := by decide +kernel
private theorem acc512 : chunk 0 512 = 315585461745 := by
  change chunk 0 (480+32) = _
  rw [chunk_add,acc480,chunk480]

private theorem chunk512 : chunk 512 32 = 5385123 := by decide +kernel
private theorem acc544 : chunk 0 544 = 315590846868 := by
  change chunk 0 (512+32) = _
  rw [chunk_add,acc512,chunk512]

private theorem chunk544 : chunk 544 32 = 7947459 := by decide +kernel
private theorem acc576 : chunk 0 576 = 315598794327 := by
  change chunk 0 (544+32) = _
  rw [chunk_add,acc544,chunk544]

private theorem chunk576 : chunk 576 32 = 8519185 := by decide +kernel
private theorem acc608 : chunk 0 608 = 315607313512 := by
  change chunk 0 (576+32) = _
  rw [chunk_add,acc576,chunk576]

private theorem chunk608 : chunk 608 32 = 5210320 := by decide +kernel
private theorem acc640 : chunk 0 640 = 315612523832 := by
  change chunk 0 (608+32) = _
  rw [chunk_add,acc608,chunk608]

private theorem chunk640 : chunk 640 32 = 7096218 := by decide +kernel
private theorem acc672 : chunk 0 672 = 315619620050 := by
  change chunk 0 (640+32) = _
  rw [chunk_add,acc640,chunk640]

private theorem chunk672 : chunk 672 32 = 5336535 := by decide +kernel
private theorem acc704 : chunk 0 704 = 315624956585 := by
  change chunk 0 (672+32) = _
  rw [chunk_add,acc672,chunk672]

private theorem chunk704 : chunk 704 32 = 3842018 := by decide +kernel
private theorem acc736 : chunk 0 736 = 315628798603 := by
  change chunk 0 (704+32) = _
  rw [chunk_add,acc704,chunk704]

private theorem chunk736 : chunk 736 32 = 4447636 := by decide +kernel
private theorem acc768 : chunk 0 768 = 315633246239 := by
  change chunk 0 (736+32) = _
  rw [chunk_add,acc736,chunk736]

private theorem chunk768 : chunk 768 32 = 3279495 := by decide +kernel
private theorem acc800 : chunk 0 800 = 315636525734 := by
  change chunk 0 (768+32) = _
  rw [chunk_add,acc768,chunk768]

private theorem chunk800 : chunk 800 32 = 4466393 := by decide +kernel
private theorem acc832 : chunk 0 832 = 315640992127 := by
  change chunk 0 (800+32) = _
  rw [chunk_add,acc800,chunk800]

private theorem chunk832 : chunk 832 32 = 3429908 := by decide +kernel
private theorem acc864 : chunk 0 864 = 315644422035 := by
  change chunk 0 (832+32) = _
  rw [chunk_add,acc832,chunk832]

private theorem chunk864 : chunk 864 32 = 2573015 := by decide +kernel
private theorem acc896 : chunk 0 896 = 315646995050 := by
  change chunk 0 (864+32) = _
  rw [chunk_add,acc864,chunk864]

private theorem chunk896 : chunk 896 32 = 1803596 := by decide +kernel
private theorem acc928 : chunk 0 928 = 315648798646 := by
  change chunk 0 (896+32) = _
  rw [chunk_add,acc896,chunk896]

private theorem chunk928 : chunk 928 32 = 2823569 := by decide +kernel
private theorem acc960 : chunk 0 960 = 315651622215 := by
  change chunk 0 (928+32) = _
  rw [chunk_add,acc928,chunk928]

private theorem chunk960 : chunk 960 32 = 2617184 := by decide +kernel
private theorem acc992 : chunk 0 992 = 315654239399 := by
  change chunk 0 (960+32) = _
  rw [chunk_add,acc960,chunk960]

private theorem chunk992 : chunk 992 32 = 2444161 := by decide +kernel
private theorem acc1024 : chunk 0 1024 = 315656683560 := by
  change chunk 0 (992+32) = _
  rw [chunk_add,acc992,chunk992]

private theorem chunk1024 : chunk 1024 32 = 2310625 := by decide +kernel
private theorem acc1056 : chunk 0 1056 = 315658994185 := by
  change chunk 0 (1024+32) = _
  rw [chunk_add,acc1024,chunk1024]

private theorem chunk1056 : chunk 1056 32 = 1748438 := by decide +kernel
private theorem acc1088 : chunk 0 1088 = 315660742623 := by
  change chunk 0 (1056+32) = _
  rw [chunk_add,acc1056,chunk1056]

private theorem chunk1088 : chunk 1088 32 = 2473841 := by decide +kernel
private theorem acc1120 : chunk 0 1120 = 315663216464 := by
  change chunk 0 (1088+32) = _
  rw [chunk_add,acc1088,chunk1088]

private theorem chunk1120 : chunk 1120 32 = 1166836 := by decide +kernel
private theorem acc1152 : chunk 0 1152 = 315664383300 := by
  change chunk 0 (1120+32) = _
  rw [chunk_add,acc1120,chunk1120]

private theorem chunk1152 : chunk 1152 32 = 1469726 := by decide +kernel
private theorem acc1184 : chunk 0 1184 = 315665853026 := by
  change chunk 0 (1152+32) = _
  rw [chunk_add,acc1152,chunk1152]

private theorem chunk1184 : chunk 1184 32 = 1393413 := by decide +kernel
private theorem acc1216 : chunk 0 1216 = 315667246439 := by
  change chunk 0 (1184+32) = _
  rw [chunk_add,acc1184,chunk1184]

private theorem chunk1216 : chunk 1216 32 = 1660517 := by decide +kernel
private theorem acc1248 : chunk 0 1248 = 315668906956 := by
  change chunk 0 (1216+32) = _
  rw [chunk_add,acc1216,chunk1216]

private theorem chunk1248 : chunk 1248 32 = 1248874 := by decide +kernel
private theorem acc1280 : chunk 0 1280 = 315670155830 := by
  change chunk 0 (1248+32) = _
  rw [chunk_add,acc1248,chunk1248]

private theorem chunk1280 : chunk 1280 32 = 2085569 := by decide +kernel
private theorem acc1312 : chunk 0 1312 = 315672241399 := by
  change chunk 0 (1280+32) = _
  rw [chunk_add,acc1280,chunk1280]

private theorem chunk1312 : chunk 1312 32 = 858293 := by decide +kernel
private theorem acc1344 : chunk 0 1344 = 315673099692 := by
  change chunk 0 (1312+32) = _
  rw [chunk_add,acc1312,chunk1312]

private theorem chunk1344 : chunk 1344 32 = 803121 := by decide +kernel
private theorem acc1376 : chunk 0 1376 = 315673902813 := by
  change chunk 0 (1344+32) = _
  rw [chunk_add,acc1344,chunk1344]

private theorem chunk1376 : chunk 1376 32 = 517882 := by decide +kernel
private theorem acc1408 : chunk 0 1408 = 315674420695 := by
  change chunk 0 (1376+32) = _
  rw [chunk_add,acc1376,chunk1376]

private theorem chunk1408 : chunk 1408 32 = 1474802 := by decide +kernel
private theorem acc1440 : chunk 0 1440 = 315675895497 := by
  change chunk 0 (1408+32) = _
  rw [chunk_add,acc1408,chunk1408]

private theorem chunk1440 : chunk 1440 32 = 1179609 := by decide +kernel
private theorem acc1472 : chunk 0 1472 = 315677075106 := by
  change chunk 0 (1440+32) = _
  rw [chunk_add,acc1440,chunk1440]

private theorem chunk1472 : chunk 1472 32 = 1354378 := by decide +kernel
private theorem acc1504 : chunk 0 1504 = 315678429484 := by
  change chunk 0 (1472+32) = _
  rw [chunk_add,acc1472,chunk1472]

private theorem chunk1504 : chunk 1504 32 = 648155 := by decide +kernel
private theorem acc1536 : chunk 0 1536 = 315679077639 := by
  change chunk 0 (1504+32) = _
  rw [chunk_add,acc1504,chunk1504]

private theorem chunk1536 : chunk 1536 1 = 0 := by decide +kernel
private theorem acc1537 : chunk 0 1537 = 315679077639 := by
  change chunk 0 (1536+1) = _
  rw [chunk_add,acc1536,chunk1536]
 
theorem prime_loss_check : ∑ p ∈ trialPrimes, units p = 315679077639 := by
  rw [trialPrimes,Finset.sum_filter]
  simpa only [chunk,zero_add] using acc1537


end ChenSections.LowerRowProof.MertensCert
