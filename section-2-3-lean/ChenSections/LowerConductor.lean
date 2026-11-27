import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The conductor moments of the full switched sieve, from the finite generating
expression in first-cell-proof.tex. Each nontrivial conductor chooses any subset
of the three head primes and at most two of the twelve tail primes. -/

namespace ChenSections.LowerConductor

noncomputable section

private theorem exp_upper_test {x b y : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (ht : b ≤ ∑ i ∈ Finset.range 16, (x/8)^i / (i.factorial : ℝ))
    (hp : y ≤ b^8) : y ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ x/8 by positivity) 16
  have hm := pow_le_pow_left₀ hb (le_trans ht h) 8
  rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (x/8) = x by push_cast; ring] at hm
  exact le_trans hp hm

private def localT (p : ℕ) : ℝ := (2*(p:ℝ)-3) / ((p:ℝ)*(p-2))

/-- Two outward rational bounds with denominator 10^10 for a sieve prime. -/
structure PrimeBound where
  prime : ℕ
  logNumerator : ℕ
  rootNumerator : ℕ
  log_le : Real.log (prime:ℝ) ≤ (logNumerator:ℝ) / 10000000000
  root_le : Real.sqrt (localT prime) ≤ (rootNumerator:ℝ) / 10000000000

local macro "prime_log_upper " b:term : tactic => `(tactic|
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr
    (exp_upper_test (b:=$b) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)))

local macro "prime_sqrt_upper" : tactic => `(tactic|
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num [localT]⟩)

private def p3 : PrimeBound :=
  ⟨3, 10986122888, 10000000001, by prime_log_upper 1.1472026904587, by prime_sqrt_upper⟩

private def p5 : PrimeBound :=
  ⟨5, 16094379126, 6831300512, by prime_log_upper 1.2228445450192, by prime_sqrt_upper⟩

private def p7 : PrimeBound :=
  ⟨7, 19459101492, 5606119107, by prime_log_upper 1.2753731068815, by prime_sqrt_upper⟩

private def p11 : PrimeBound :=
  ⟨11, 23978952729, 4380858273, by prime_log_upper 1.3495037187366, by prime_sqrt_upper⟩

private def p13 : PrimeBound :=
  ⟨13, 25649493576, 4010475794, by prime_log_upper 1.3779800151604, by prime_sqrt_upper⟩

private def p17 : PrimeBound :=
  ⟨17, 28332133442, 3486669293, by prime_log_upper 1.4249712926729, by prime_sqrt_upper⟩

private def p19 : PrimeBound :=
  ⟨19, 29444389793, 3291794848, by prime_log_upper 1.4449213231174, by prime_sqrt_upper⟩

private def p23 : PrimeBound :=
  ⟨23, 31354942161, 2983737844, by prime_log_upper 1.4798441482765, by prime_sqrt_upper⟩

private def p29 : PrimeBound :=
  ⟨29, 33672958301, 2650333121, by prime_log_upper 1.5233501853388, by prime_sqrt_upper⟩

private def p31 : PrimeBound :=
  ⟨31, 34339872046, 2561805538, by prime_log_upper 1.5361025557684, by prime_sqrt_upper⟩

private def p37 : PrimeBound :=
  ⟨37, 36109179128, 2341500692, by prime_log_upper 1.5704539836161, by prime_sqrt_upper⟩

private def p41 : PrimeBound :=
  ⟨41, 37135720669, 2222743322, by prime_log_upper 1.5907355325631, by prime_sqrt_upper⟩

private def p43 : PrimeBound :=
  ⟨43, 37612001158, 2169765954, by prime_log_upper 1.6002342335105, by prime_sqrt_upper⟩

private def p47 : PrimeBound :=
  ⟨47, 38501476019, 2074271072, by prime_log_upper 1.6181256128064, by prime_sqrt_upper⟩

private def p53 : PrimeBound :=
  ⟨53, 39702919137, 1952070911, by prime_log_upper 1.6426100804840, by prime_sqrt_upper⟩

private def head : List PrimeBound := [p3,p5,p7]
private def tail : List PrimeBound := [p11,p13,p17,p19,p23,p29,p31,p37,p41,p43,p47,p53]

private def density (p : PrimeBound) : ℚ := 1 / ((p.prime:ℚ)-1)
private def surviving (p : PrimeBound) : ℚ := 1 - density p

private def pairs : List PrimeBound → List (PrimeBound × PrimeBound)
  | [] => []
  | p :: ps => ps.map (fun q => (p,q)) ++ pairs ps

private def tailPrincipal : ℚ := 1 - (tail.map density).sum +
    ((pairs tail).map (fun (p,q) => density p * density q)).sum

private def tailTerms : List (ℚ × List PrimeBound) :=
  [(tailPrincipal, [])] ++
  tail.map (fun p => ((1 - (tail.map density).sum + density p) * surviving p, [p])) ++
  (pairs tail).map (fun (p,q) => (surviving p * surviving q, [p,q]))

/-- Iterate over all nonempty selections. The constant factor from the head is
the same for every selection because all three head primes are expanded fully. -/
private def terms : List (ℚ × List PrimeBound) :=
  (head.sublists.flatMap (fun hs => tailTerms.map
    (fun (c,ts) => ((head.map surviving).prod * c, hs ++ ts)))).filter
    (fun term => !term.2.isEmpty)

theorem nontrivial_conductor_count : terms.length = 631 := by decide +kernel

private def conductor (ps : List PrimeBound) : ℕ := (ps.map PrimeBound.prime).prod

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem distinct_conductors : (terms.map (fun term => conductor term.2)).Nodup := by
  decide +kernel

private def signedModuli : List (ℕ × ℚ) :=
  (head.sublists.flatMap (fun hs => tailTerms.map (fun term => hs ++ term.2))).map
    (fun ps => (conductor ps, (-1:ℚ)^ps.length /
      (ps.map (fun p => (p.prime:ℚ)-1)).prod))

/-- A_f is the sum of the signed sieve coefficient divided by φ(d) over
all moduli divisible by f. The squarefree moduli here have φ(d)=∏(p-1). -/
private def rawCoefficient (f : ℕ) : ℚ :=
  ((signedModuli.filter (fun (d,_) => d % f == 0)).map Prod.snd).sum

private def primitiveCount (ps : List PrimeBound) : ℚ :=
  (ps.map (fun p => (p.prime:ℚ)-2)).prod

private theorem selected_primes (term : ℚ × List PrimeBound) (ht : term ∈ terms)
    (p : PrimeBound) (hp : p ∈ term.2) : 3 ≤ p.prime ∧ Nat.Prime p.prime := by
  have hall : terms.all (fun t =>
      t.2.all (fun r => decide (3 ≤ r.prime ∧ Nat.Prime r.prime))) = true := by decide +kernel
  simpa using (List.all_eq_true.mp ((List.all_eq_true.mp hall) term ht)) p hp

private theorem selected_distinct (term : ℚ × List PrimeBound) (ht : term ∈ terms) :
    (term.2.map PrimeBound.prime).Nodup := by
  have hall : terms.all
      (fun t => decide ((t.2.map PrimeBound.prime).Nodup)) = true := by decide +kernel
  simpa using (List.all_eq_true.mp hall) term ht

private theorem totient_surviving (ps : List PrimeBound)
    (hp : ∀ p ∈ ps, 3 ≤ p.prime ∧ Nat.Prime p.prime) (hd : (ps.map PrimeBound.prime).Nodup) :
    (Nat.totient (conductor ps) : ℚ) * (ps.map surviving).prod = primitiveCount ps := by
  induction ps with
  | nil => norm_num [conductor, primitiveCount]
  | cons p ps ih =>
    have hh := hp p (by simp)
    have hrest : ∀ q ∈ ps, 3 ≤ q.prime ∧ Nat.Prime q.prime :=
      fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hd' := List.nodup_cons.mp hd
    have hc : p.prime.Coprime (conductor ps) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      apply (Nat.coprime_primes hh.2 (hrest r hr).2).mpr
      exact fun he => hd'.1 (List.mem_map.mpr ⟨r,hr,he.symm⟩)
    have h₁ : 1 ≤ p.prime := by omega
    have hq : (3:ℚ) ≤ p.prime := by exact_mod_cast hh.1
    have hlocal : ((p.prime-1:ℕ):ℚ)*surviving p = (p.prime:ℚ)-2 := by
      rw [Nat.cast_sub h₁]
      unfold surviving density
      have hne : (p.prime:ℚ) - 1 ≠ 0 := by linarith
      push_cast
      field_simp
      ring
    change (Nat.totient (p.prime * conductor ps):ℚ) * (surviving p * (ps.map surviving).prod) =
      ((p.prime:ℚ)-2) * primitiveCount ps
    rw [Nat.totient_mul hc, Nat.totient_prime hh.2, Nat.cast_mul, ← hlocal, ← ih hrest hd'.2]
    ring

private theorem conductor_pos (ps : List PrimeBound) (h : ∀ p ∈ ps, 3 ≤ p.prime) :
    0 < conductor ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    exact Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 3) (h p (by simp)))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem conductor_factors (ps : List PrimeBound) (h : ∀ p ∈ ps, 3 ≤ p.prime) :
    Real.log (conductor ps : ℝ) = (ps.map (fun p => Real.log (p.prime:ℝ))).sum ∧
    Real.sqrt ((ps.map (fun p => localT p.prime)).prod) =
      (ps.map (fun p => Real.sqrt (localT p.prime))).prod := by
  induction ps with
  | nil => norm_num [conductor]
  | cons p ps ih =>
    have hn : (3:ℝ) ≤ p.prime := by exact_mod_cast h p (by simp)
    have h' : ∀ q ∈ ps, 3 ≤ q.prime := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hpos : (0:ℝ) < conductor ps := by exact_mod_cast conductor_pos ps h'
    have ht : 0 ≤ localT p.prime := by
      unfold localT
      exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    obtain ⟨hlog, hroot⟩ := ih h'
    change Real.log (((p.prime * conductor ps : ℕ):ℝ)) = _ ∧ _ = _
    rw [Nat.cast_mul, Real.log_mul (by linarith : (p.prime:ℝ) ≠ 0) hpos.ne', hlog]
    simp [Real.sqrt_mul ht, hroot]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem raw_coefficient_certificate :
    terms.all (fun term =>
      decide (|rawCoefficient (conductor term.2)| * primitiveCount term.2 = term.1)) = true := by
  decide +kernel

/-- In each of the 631 terms the generating weight equals φ(f)|A_f|D(f):
on these squarefree conductors φ(f)D(f) is ∏(p-2). -/
theorem generating_coefficient_eq_raw (term : ℚ × List PrimeBound) (h : term ∈ terms) :
    |rawCoefficient (conductor term.2)| * primitiveCount term.2 = term.1 := by
  simpa using (List.all_eq_true.mp raw_coefficient_certificate) term h

private def logUpper (p : PrimeBound) : ℚ := (p.logNumerator:ℚ)/10000000000
private def rootUpper (p : PrimeBound) : ℚ := (p.rootNumerator:ℚ)/10000000000

private theorem log_domination (ps : List PrimeBound) :
    0 ≤ (ps.map (fun p => Real.log (p.prime:ℝ))).sum ∧
    (ps.map (fun p => Real.log (p.prime:ℝ))).sum ≤ (((ps.map logUpper).sum : ℚ):ℝ) := by
  induction ps with
  | nil => norm_num
  | cons p ps ih =>
    have hn : 0 ≤ Real.log (p.prime:ℝ) := by
      cases hh : p.prime with
      | zero => simp
      | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    exact ⟨add_nonneg hn ih.1, add_le_add (by simpa [logUpper] using p.log_le) ih.2⟩

private theorem root_domination (ps : List PrimeBound) :
    0 ≤ (ps.map (fun p => Real.sqrt (localT p.prime))).prod ∧
    (ps.map (fun p => Real.sqrt (localT p.prime))).prod ≤
      (((ps.map rootUpper).prod:ℚ):ℝ) := by
  induction ps with
  | nil => norm_num
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, Rat.cast_mul]
    have hp : Real.sqrt (localT p.prime) ≤ (rootUpper p:ℝ) := by
      simpa [rootUpper] using p.root_le
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) ih.1,
      mul_le_mul hp ih.2 ih.1 ((Real.sqrt_nonneg _).trans hp)⟩

private def realContribution (half : Bool) (k : ℕ) (term : ℚ × List PrimeBound) : ℝ :=
  |(term.1:ℝ)| *
    (if half then (term.2.map (fun p => Real.sqrt (localT p.prime))).prod else 1) *
    (term.2.map (fun p => Real.log (p.prime:ℝ))).sum ^ k

private def rationalContribution (half : Bool) (k : ℕ) (term : ℚ × List PrimeBound) : ℚ :=
  |term.1| * (if half then (term.2.map rootUpper).prod else 1) *
    (term.2.map logUpper).sum ^ k

private theorem contribution_bound (half : Bool) (k : ℕ) (term : ℚ × List PrimeBound) :
    realContribution half k term ≤ ((rationalContribution half k term:ℚ):ℝ) := by
  have hl := log_domination term.2
  have hr := root_domination term.2
  have hk := pow_le_pow_left₀ hl.1 hl.2 k
  cases half with
  | false =>
    simpa [realContribution, rationalContribution] using
      (mul_le_mul_of_nonneg_left hk (abs_nonneg (term.1:ℝ)))
  | true =>
    simpa [realContribution, rationalContribution] using
      (mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg (term.1:ℝ))) hk
        (pow_nonneg hl.1 k) (mul_nonneg (abs_nonneg _) (hr.1.trans hr.2)))

private theorem sum_bound (half : Bool) (k : ℕ) (ts : List (ℚ × List PrimeBound)) :
    (ts.map (realContribution half k)).sum ≤
      (((ts.map (rationalContribution half k)).sum:ℚ):ℝ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    exact add_le_add (contribution_bound half k t) ih

/-- Each term uses the exact local coefficient, the product of the `t_p^σ`
and the kth power of the sum of the logarithms of the selected primes.
`half = false` selects σ=0, and `half = true` selects σ=1/2. -/
def conductorMoment (half : Bool) (k : ℕ) : ℝ :=
  (terms.map (realContribution half k)).sum

/-- The same real sum computed from the original signed coefficient at each
modulus, before any regrouping by its head and tail primes. -/
def rawConductorMoment (half : Bool) (k : ℕ) : ℝ :=
  (terms.map (fun term =>
    |((|rawCoefficient (conductor term.2)| *
      ((Nat.totient (conductor term.2):ℚ)*(term.2.map surviving).prod) : ℚ):ℝ)| *
    (if half then Real.sqrt ((term.2.map (fun p => localT p.prime)).prod) else 1) *
    Real.log (conductor term.2 : ℝ)^k)).sum

theorem rawConductorMoment_eq (half : Bool) (k : ℕ) :
    rawConductorMoment half k = conductorMoment half k := by
  unfold rawConductorMoment conductorMoment
  apply congrArg List.sum
  apply List.map_congr_left
  intro term ht
  obtain ⟨hlog,hroot⟩ := conductor_factors term.2 (fun p hp => (selected_primes term ht p hp).1)
  rw [totient_surviving term.2 (selected_primes term ht) (selected_distinct term ht),
    generating_coefficient_eq_raw term ht, hlog, hroot]
  rfl

private def rationalUpper (half : Bool) (k : ℕ) : ℚ :=
  (terms.map (rationalContribution half k)).sum

theorem conductorMoment_le (half : Bool) (k : ℕ) :
    conductorMoment half k ≤ (rationalUpper half k:ℝ) := sum_bound half k terms

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certified_table :
    rationalUpper false 0 < 166.575 ∧ rationalUpper false 1 < 1433.487 ∧
    rationalUpper false 2 < 12916.281 ∧ rationalUpper true 0 < 11.3860 ∧
    rationalUpper true 1 < 80.7824 ∧ rationalUpper true 2 < 637.8431 := by
  decide +kernel

theorem six_conductor_moments :
    conductorMoment false 0 < 166.575 ∧ conductorMoment false 1 < 1433.487 ∧
    conductorMoment false 2 < 12916.281 ∧ conductorMoment true 0 < 11.3860 ∧
    conductorMoment true 1 < 80.7824 ∧ conductorMoment true 2 < 637.8431 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := certified_table
  refine ⟨(conductorMoment_le _ _).trans_lt ?_, (conductorMoment_le _ _).trans_lt ?_,
    (conductorMoment_le _ _).trans_lt ?_, (conductorMoment_le _ _).trans_lt ?_,
    (conductorMoment_le _ _).trans_lt ?_, (conductorMoment_le _ _).trans_lt ?_⟩
  · exact lt_of_lt_of_le (Rat.cast_lt.mpr h₀ : (_ : ℝ) < ((166.575 : ℚ):ℝ)) (by norm_num)
  · exact lt_of_lt_of_le (Rat.cast_lt.mpr h₁ : (_ : ℝ) < ((1433.487 : ℚ):ℝ)) (by norm_num)
  · exact lt_of_lt_of_le (Rat.cast_lt.mpr h₂ : (_ : ℝ) < ((12916.281 : ℚ):ℝ)) (by norm_num)
  · exact lt_of_lt_of_le (Rat.cast_lt.mpr h₃ : (_ : ℝ) < ((11.3860 : ℚ):ℝ)) (by norm_num)
  · exact lt_of_lt_of_le (Rat.cast_lt.mpr h₄ : (_ : ℝ) < ((80.7824 : ℚ):ℝ)) (by norm_num)
  · exact lt_of_lt_of_le (Rat.cast_lt.mpr h₅ : (_ : ℝ) < ((637.8431 : ℚ):ℝ)) (by norm_num)

/-- The six printed inequalities for the original signed sieve coefficients,
using Mathlib's totient, logarithm of the integer conductor and square root
of its complete t-product. -/
theorem six_raw_conductor_moments :
    rawConductorMoment false 0 < 166.575 ∧ rawConductorMoment false 1 < 1433.487 ∧
    rawConductorMoment false 2 < 12916.281 ∧ rawConductorMoment true 0 < 11.3860 ∧
    rawConductorMoment true 1 < 80.7824 ∧ rawConductorMoment true 2 < 637.8431 := by
  simpa only [rawConductorMoment_eq] using six_conductor_moments

/-- Signed values λ_d/φ(d) at the 632 actual full-sieve moduli. -/
def signedModulusTable : List (ℕ × ℚ) := signedModuli

/-- The generating coefficients indexed by lists of ordinary natural primes. -/
def indexedPrimeConductors : List (ℚ × List ℕ) :=
  terms.map (fun t => (t.1,t.2.map PrimeBound.prime))

/-- The coefficient of a primitive conductor, directly from signed moduli. -/
def coefficientAt (f : ℕ) : ℚ :=
  ((signedModulusTable.filter (fun (d,_) => d % f == 0)).map Prod.snd).sum

theorem coefficientAt_selected (a : ℚ × List ℕ) (ha : a ∈ indexedPrimeConductors) :
    |coefficientAt a.2.prod| * (a.2.map (fun p : ℕ => (p:ℚ)-2)).prod = a.1 := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  simpa [coefficientAt,signedModulusTable,rawCoefficient,primitiveCount,conductor,List.map_map,
    Function.comp_def] using generating_coefficient_eq_raw t ht

theorem indexed_primes_nodup (a : ℚ × List ℕ) (ha : a ∈ indexedPrimeConductors) :
    a.2.Nodup := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact selected_distinct t ht

theorem indexed_prime_bounds (a : ℚ × List ℕ) (ha : a ∈ indexedPrimeConductors)
    {p : ℕ} (hp : p ∈ a.2) : 3 ≤ p ∧ p.Prime := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact selected_primes t ht r hr

theorem conductorMoment_by_primeLists (half : Bool) (k : ℕ) : conductorMoment half k =
    (indexedPrimeConductors.map (fun a => |(a.1:ℝ)| *
      (if half then (a.2.map (fun p : ℕ => Real.sqrt ((2*(p:ℝ)-3)/((p:ℝ)*(p-2))))).prod else 1) *
      (a.2.map (fun p : ℕ => Real.log (p:ℝ))).sum^k)).sum := by
  unfold conductorMoment indexedPrimeConductors
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp [realContribution,localT,List.map_map,Function.comp_def]

end

end ChenSections.LowerConductor

