module
public import CartanDetection.GeometryBase
public import TauCeti.Geometry.Lie.Functor

/-! Naturality of the exponential in tangent coordinates at the identity. -/
@[expose] public section
noncomputable section
open Manifold TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection
variable (H : CompactLie)
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

theorem map_tangentExp (f : ContMDiffMonoidMorphism (model H.E) (model H.E) ∞ H.G H.G) (v : H.E) :
    f (mulInvariantExp (I := (model H.E)) (G := H.G) v) =
    mulInvariantExp (I := (model H.E)) (G := H.G) (mfderiv (model H.E) (model H.E) (f : H.G → H.G) (1 : H.G) v) := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := (model H.E)) (n := ∞) (by simp) (1 : H.G))
  obtain ⟨D, rfl⟩ := e.surjective v
  have he : f (lieExp D) = lieExp (lieMap f D) := map_lieExp f D
  rw [lieExp_eq_mulInvariantExp, lieExp_eq_mulInvariantExp] at he
  have hd := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap f D
  simp only [leftInvariantDerivationLieEquivGroupLieAlgebra_apply] at hd
  change f (mulInvariantExp (I := model H.E) (G := H.G) (e D)) =
    mulInvariantExp (I := model H.E) (G := H.G) (mfderiv (model H.E) (model H.E) f 1 (e D))
  simpa only [e, leftInvariantDerivationLieEquivGroupLieAlgebra_apply] using
    he.trans (congrArg (fun w : H.E => mulInvariantExp (I := model H.E) (G := H.G) w) hd)

end CartanDetection
