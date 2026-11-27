import ChenSections.SharedWindowsSieveCore
import Mathlib.Data.Finset.Card

namespace ChenSections.LongWindowsPower
open Finset

def primeBases (b : ℕ) := (range (b+1)).filter Nat.Prime
def primeCount (a b : ℕ) := ∑ n ∈ Ico a b, if n.Prime then 1 else 0
def countChecked (n witness : ℕ) := if 1 < witness ∧ witness < n ∧ n % witness = 0 then 0 else 1

def checkCount : ℕ → ℕ → ℕ → ℕ
  | 0, a, data => countChecked a data
  | k+1,a,data => checkCount k a (data%(1<<<(10*2^k))) +
      checkCount k (a+2^k) (data>>>(10*2^k))

theorem appendCount {a b c x y : ℕ} (hab : a≤b) (hbc : b≤c)
    (h : primeCount a b ≤ x) (h' : primeCount b c ≤ y) : primeCount a c ≤ x+y := by
  unfold primeCount at *
  rw [←Finset.sum_Ico_consecutive _ hab hbc]
  omega

theorem countBlock (k a data : ℕ) : primeCount a (a+2^k) ≤ checkCount k a data := by
  induction k generalizing a data with
  | zero =>
    simp only [pow_zero,primeCount,Nat.Ico_succ_singleton,Finset.sum_singleton,checkCount,countChecked]
    by_cases h : a.Prime
    · have hn : ¬(1<data ∧ data<a ∧ a%data=0) := by
        rintro ⟨hl,hu,hd⟩
        have hh := (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hd)
        omega
      simp [h,hn]
    · simp [h]
  | succ k ih =>
    rw [show a+2^(k+1)=a+2^k+2^k by simp [pow_succ,Nat.mul_two,Nat.add_assoc],checkCount]
    exact appendCount (Nat.le_add_right _ _) (Nat.le_add_right _ _) (ih _ _) (ih _ _)

theorem certifyCount (k a data value : ℕ) (h : checkCount k a data = value) :
    primeCount a (a+2^k) ≤ value := h ▸ countBlock k a data

theorem card_bases (b : ℕ) : (primeBases b).card = primeCount 0 (b+1) := by
  simp only [primeBases,primeCount,Nat.Ico_zero_eq_range]
  rw [←sum_filter]
  simp

end ChenSections.LongWindowsPower
