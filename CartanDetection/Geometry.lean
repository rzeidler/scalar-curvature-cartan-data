module
public import CartanDetection.LiftedPresentation

/-! Existence of the simply connected compact symmetric presentation. -/
@[expose] public section
namespace CartanDetection

/-- Existence of the compatible simply connected presentation (not part of the input).
`SymmetricSpace.liftedGroup`, `liftedInvolution` and `liftedOrbit` supply the covering Lie
group, involution and transitive projection. `presentationOfLift` assembles these from
compactness upstairs, the reverse fixed-subgroup inclusion, and an invariant metric
calibrated on the negative eigenspace. None of these three facts is assumed on X. -/
theorem presentation_exists (X : SymmetricSpace) : Nonempty (Presentation X) := by sorry

end CartanDetection
