module
public import CartanDetection.LiftedPresentation
public import CartanDetection.NormalizedRoots

/-! Existence of the simply connected compact symmetric presentation. -/
@[expose] public section
namespace CartanDetection

/-- Existence of the compatible simply connected presentation (not part of the input).
`SymmetricSpace.liftedGroup`, `liftedInvolution` and `liftedOrbit` supply the covering Lie
group, involution and transitive projection. `liftedGroupCompact` proves this group is
compact. `presentationOfLift` now needs the reverse fixed-subgroup inclusion and an
invariant metric calibrated on the negative eigenspace. Neither is assumed on X. -/
theorem presentation_exists (X : SymmetricSpace) : Nonempty (Presentation X) := by sorry

end CartanDetection
