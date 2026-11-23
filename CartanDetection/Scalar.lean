module
public import CartanDetection.Construction
public import Mathlib.Analysis.Convex.Hull

/-! Proposition 3.16 via the weight hull of the isotropy spin module Σ_p. -/
@[expose] public section
noncomputable section
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

/-- Coordinates in the real dual of Lie(T_K), orthonormal for the dual compatible metric. -/
abbrev Weight := Euc (construction P).rankK
/-- Infinitesimal weights of the full action, using the torus in the chosen construction. -/
def fullWeights (D : CartanDatum P) : Set (Weight P) := by sorry
/-- Weights of the full isotropy spin module, not the adjoint spin module of G. -/
def spinWeights : Set (Weight P) := by sorry
/-- Half-sum of positive K-roots in the same coordinates. -/
def weylVector : Weight P := by sorry

def casimirValue (μ : Weight P) : ℝ := inner ℝ μ (μ + (2 : ℝ) • weylVector P)

/-- Lemma 3.17. -/
theorem coefficient_weight_hull :
    fullWeights P (construction P).datum ⊆ convexHull ℝ (spinWeights P) := by sorry

/-- Lemma 3.18. -/
theorem spin_weight_bound {μ : Weight P} (h : μ ∈ convexHull ℝ (spinWeights P)) :
    casimirValue P μ ≤ scalarCurvature X (P.proj 1) / 8 := by sorry

/-- The metric highest-weight formula on irreducible summands and orthogonal decomposition.
A bound for all weights in particular bounds the highest weights. -/
theorem scalarDetecting_of_weight_bound (D : CartanDatum P)
    (h : ∀ μ ∈ fullWeights P D, casimirValue P μ ≤ scalarCurvature X (P.proj 1) / 8) :
    ScalarDetecting D := by sorry

theorem constructed_scalarDetecting : ScalarDetecting (construction P).datum :=
  scalarDetecting_of_weight_bound P _ fun _ h => spin_weight_bound P (coefficient_weight_hull P h)

end CartanDetection
