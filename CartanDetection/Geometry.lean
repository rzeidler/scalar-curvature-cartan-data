module
public import CartanDetection.LiftedFixed

/-! Existence of the simply connected compact symmetric presentation. -/
@[expose] public section
namespace CartanDetection

/-- Existence of the compatible simply connected presentation (not part of the input).
`SymmetricSpace.liftedGroup`, `liftedInvolution` and `liftedOrbit` supply the covering Lie
group, involution and transitive projection. `liftedGroupCompact` proves this group is
compact. `liftedFixed_eq_stabilizer` identifies its full fixed group. Only an invariant
metric calibrated on the negative eigenspace is still needed by `presentationOfLift`. -/
theorem presentation_exists (X : SymmetricSpace) : Nonempty (Presentation X) := by sorry

end CartanDetection
