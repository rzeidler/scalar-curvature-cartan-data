module
public import CartanDetection.Lib.Geometry
public import CartanDetection.Lib.DegreeAssembly
public import CartanDetection.Lib.EulerConstant
public import CartanDetection.Lib.ScalarConstructed
public import CartanDetection.Lib.ConstructionDef
public import CartanDetection.Lib.InvolutionData
public import CartanDetection.OrientationIdentity

/-! The main theorem: existence of a Cartan datum detecting degree and scalar curvature. Degree
detection is stated in real de Rham cohomology. The orientation identity it needs is proved in
`CartanDetection.OrientationIdentity`. -/
@[expose] public section
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

/-- Degree detection from the orientation identity: the orientation identity on the presentation group
for the fundamental representations of the construction gives degree detection. -/
theorem degreeDetecting_of_orientation
    (h : FundamentalOrientationIdentity (construction P).reps) :
    DegreeDetecting (construction P).datum :=
  (exists_orientationFlag P).elim fun oF =>
    degreeDetecting_of_euler P (construction P) oF (fun oX => exists_euler_const P oF oX) h

/-- Degree detection for the constructed Cartan datum. -/
theorem degreeDetecting_construction : DegreeDetecting (construction P).datum :=
  degreeDetecting_of_orientation P (fundamentalOrientationIdentity_construction P)

/-- Main theorem: one compatible presentation and one datum detecting both degree and scalar
curvature. -/
theorem exists_detecting_cartan_datum (X : SymmetricSpace) :
    ∃ (P : Presentation X) (D : CartanDatum P), DegreeDetecting D ∧ ScalarDetecting D := by
  obtain ⟨P⟩ := presentation_exists X
  exact ⟨P, (construction P).datum, degreeDetecting_construction P, constructed_scalarDetecting P⟩

end CartanDetection
