module
public import CartanDetection.Construction
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! Proposition 3.16 via the weight hull of the isotropy spin module Σ_p. -/
@[expose] public section
noncomputable section
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

/-- Infinitesimal weights live in the real dual of Lie(T_K). -/
abbrev Weight := Module.Dual ℝ (torusLie P)

/-- Raise a covector using the restricted presentation metric, not an auxiliary chart norm. -/
def weightSharp : Weight P ≃ₗ[ℝ] torusLie P :=
  ((P.B.restrict (torusLie P)).toDual (by
    constructor <;> intro v hv <;> by_contra h
    all_goals
      have hn : (v : P.group.E) ≠ 0 := fun hz => h (Subtype.ext hz)
      exact (P.posB _ hn).ne' (hv v))).symm
/-- Infinitesimal weights of the full action, using the torus in the chosen construction. -/
def fullWeights (D : CartanDatum P) : Set (Weight P) := by sorry
/-- Weights of the full isotropy spin module, not the adjoint spin module of G. -/
def spinWeights : Set (Weight P) := by sorry
/-- Half-sum of positive K-roots in the same dual space. -/
def weylVector : Weight P := by sorry

def casimirValue (μ : Weight P) : ℝ := (μ + (2 : ℝ) • weylVector P) (weightSharp P μ)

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
