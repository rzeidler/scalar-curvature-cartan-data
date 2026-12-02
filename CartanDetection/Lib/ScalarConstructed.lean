module
public import CartanDetection.Lib.ConstructionDef
public import CartanDetection.Lib.Scalar
public import CartanDetection.Lib.WeightHull

/-! Proposition 3.16 for the constructed datum. -/
@[expose] public section
noncomputable section
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

/-- Lemma 3.17. -/
theorem coefficient_weight_hull :
    fullWeights P (construction P).datum ⊆ convexHull ℝ (spinWeights P) :=
  coefficient_weight_hull' P

theorem constructed_scalarDetecting : ScalarDetecting (construction P).datum :=
  scalarDetecting_of_weight_bound P _ fun _ h => spin_weight_bound P (coefficient_weight_hull P h)

end CartanDetection
