module
public import CartanDetection.Lib.LiftedCalibration
public import CartanDetection.GeometryBase

/-! Existence of the simply connected compact symmetric presentation. -/
@[expose] public section
namespace CartanDetection

/-- Existence of the compatible simply connected presentation (not part of the input).
`SymmetricSpace.liftedGroup`, `liftedInvolution` and `liftedOrbit` supply the covering Lie
group, involution and transitive projection. `liftedGroupCompact` proves this group is
compact. `liftedFixed_eq_stabilizer` identifies its full fixed group. The metric
in `calibratedPresentation` agrees with the given metric on the negative eigenspace. -/
theorem presentation_exists (X : SymmetricSpace) : Nonempty (Presentation X) :=
  ⟨X.calibratedPresentation X.inhabited.some⟩

end CartanDetection
