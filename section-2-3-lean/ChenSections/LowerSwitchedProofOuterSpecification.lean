import ChenSections.LowerSwitchedProofOuterData
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ChenSections.LowerSwitchedProofOuterChecks

open LowerSwitchedProofOuterData
open scoped BigOperators

def envelopeNumerator (k : ℕ) : ℕ := (k*scale+(486+k)-1)/(486+k)

def positiveTerms (u v : ℕ → ℕ) (j : ℕ) := 54180*u (2*j)+36960*v (3*(j+1))+
  315*u (4*j)+84*u (5*j)+35*u (6*j)+90*u (7*j)

def negativeTerms (u v : ℕ → ℕ) (j : ℕ) := 54180*u (2*(j+1))+36960*v (3*j)+
  315*u (4*(j+1))+84*u (5*(j+1))+35*u (6*(j+1))+90*u (7*(j+1))

def roundedPrimeMass (a b : ℕ) : ℕ :=
  ∑ q ∈ Finset.Ico a b, if q.Prime then (scale+q-1)/q else 0

def rectangleTotal : ℕ := ∑ i ∈ Finset.range 274, primeMass i *
  ∑ j ∈ Finset.range 274, densityMass j * envelopeNumerator (274-i-j)

/-- Finite integer comparisons required by the real-variable quadrature. -/
class VerifiedGrid : Prop where
  powers : lowerPower 0 = scale ∧ upperPower 0 = scale ∧
    ∀ k ∈ Finset.range 1918, lowerPower (k+1)*scale ≤ lowerPower k*969233234475 ∧
      upperPower k*969233234477 ≤ upperPower (k+1)*scale
  thresholds : threshold 0 = 59*scale ∧ edge 0 = 59 ∧
    (∀ i ∈ Finset.range 274, threshold i*103178 ≤ threshold (i+1)*100000 ∧ edge i < edge (i+1)) ∧
    (∀ i ∈ Finset.range 275, threshold i ≤ edge i*scale)
  cells : ∀ j ∈ Finset.range 274, positiveTerms upperPower upperPower j ≤
    108360*densityMass j + negativeTerms lowerPower lowerPower j
  total : 129*16*100000000*rectangleTotal < 16133400*486*scale^3

end ChenSections.LowerSwitchedProofOuterChecks
