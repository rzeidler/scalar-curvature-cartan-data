module
public import CartanDetection.Lib.Geometry
public import CartanDetection.Lib.DegreeAssembly
public import CartanDetection.Lib.EulerConstant
public import CartanDetection.Lib.ScalarConstructed
public import CartanDetection.Lib.ConstructionDef
public import CartanDetection.Lib.InvolutionData

/-! Conditional Theorem 3.1. Degree detection and the orientation input are stated in real
de Rham cohomology. -/
@[expose] public section
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

/-- Proposition 3.12: the orientation identity on the presentation group
for the fundamental representations of the construction gives degree detection. -/
theorem degreeDetecting_of_orientation
    (h : FundamentalOrientationIdentity (construction P).reps) :
    DegreeDetecting (construction P).datum :=
  (exists_orientationFlag P).elim fun oF =>
    degreeDetecting_of_euler P (construction P) oF (fun oX => exists_euler_const P oF oX) h

/-- Conditional Theorem 3.1: one compatible presentation and one datum detecting both degree
and scalar curvature. The orientation input is a theorem argument, not a global axiom. -/
theorem exists_detecting_cartan_datum (h : OrientationInput) (X : SymmetricSpace) :
    ∃ (P : Presentation X) (D : CartanDatum P), DegreeDetecting D ∧ ScalarDetecting D := by
  obtain ⟨P⟩ := presentation_exists X
  exact ⟨P, (construction P).datum,
    degreeDetecting_of_orientation P (h P.group (construction P).reps (construction P).fundamental),
    constructed_scalarDetecting P⟩

end CartanDetection
