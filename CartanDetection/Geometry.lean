module
public import CartanDetection.LiftedPair

/-! Existence of the simply connected compact symmetric presentation. -/
@[expose] public section
namespace CartanDetection

/-- Existence of the compatible simply connected presentation (not part of the input).
`SymmetricSpace.liftedGroup`, `liftedInvolution` and `liftedOrbit` supply the covering Lie
group, involution and transitive projection. Still needed: compactness upstairs,
connectedness of the full fixed group, and the compatible invariant inner product. -/
theorem presentation_exists (X : SymmetricSpace) : Nonempty (Presentation X) := by sorry

end CartanDetection
