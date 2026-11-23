module
public import CartanDetection.Degree
public import CartanDetection.Scalar

@[expose] public section
namespace CartanDetection

/-- Conditional Theorem 3.1: one compatible presentation and one datum detecting both degree
and scalar curvature. The identity on G is a theorem argument, not a global axiom. -/
theorem exists_detecting_cartan_datum (h : OrientationInput) (X : SymmetricSpace) :
    ∃ (P : Presentation X) (D : CartanDatum P), DegreeDetecting D ∧ ScalarDetecting D := by
  obtain ⟨P⟩ := presentation_exists X
  refine ⟨P, (construction P).datum, degreeDetecting_of_orientation P ?_,
    constructed_scalarDetecting P⟩
  exact h P.group (construction P).reps (construction P).fundamental

end CartanDetection
