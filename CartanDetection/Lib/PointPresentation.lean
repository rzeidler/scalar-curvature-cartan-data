module
public import CartanDetection.Lib.OrbitMetric

/-! The point as a closed simply connected symmetric space, and the trivial presentation of the
point by a compact simply connected Lie group `H`: the involution is the identity, the fixed group
is all of `H`, and the metric on the Lie algebra is any adjoint-invariant inner product. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff Bundle
namespace CartanDetection

/-- The model space of the point. -/
abbrev PointE : Type := EuclideanSpace ℝ (Fin 0)

instance : Subsingleton PointE := inferInstance

instance : CompactSpace PointE := inferInstance

instance : SimplyConnectedSpace PointE := inferInstance

theorem pointE_finrank : Module.finrank ℝ PointE = 0 := by simp

/-- The point as a symmetric space. -/
abbrev pointSpace : SymmetricSpace where
  E := PointE
  M := PointE
  inhabited := ⟨0⟩
  symmetry _ := ⟨IsometryEquiv.refl _, contMDiff_id, rfl, fun _ => rfl,
    fun _ => Subsingleton.elim (α := PointE) _ _⟩

theorem pointSpace_dim : pointSpace.dim = 0 := pointE_finrank

instance : Subsingleton pointSpace.M := inferInstanceAs (Subsingleton PointE)
instance : Subsingleton pointSpace.E := inferInstanceAs (Subsingleton PointE)

variable (H : CompactLie) [SimplyConnectedSpace H.G]

/-- An adjoint-invariant inner product on the Lie algebra of `H`. -/
def pointMetric : SymmetricSpace.AdMetric (model H.E) H.G :=
  Classical.choice (SymmetricSpace.compact_adMetric (L := model H.E) (G := H.G))

/-- The trivial presentation of the point by `H`, with the identity involution. -/
def pointPresentation : Presentation pointSpace where
  group := H
  sigma := MulEquiv.refl _
  invol := fun _ => rfl
  sigmaSmooth := contMDiff_id
  proj := fun _ => (0 : PointE)
  projSmooth := contMDiff_const
  onto := fun x => ⟨1, Subsingleton.elim _ _⟩
  fiber g h := ⟨fun _ => rfl, fun _ => rfl⟩
  B := (pointMetric H).form
  symmB := (pointMetric H).symm
  posB := (pointMetric H).pos
  adInvariant := (pointMetric H).inv
  sigmaInvariant v w := by
    simp only [MulEquiv.coe_refl]
    rw [mfderiv_id]
    rfl
  horizontalIsometry g := by
    refine ⟨fun w => ⟨0, Subsingleton.elim (α := PointE) _ _⟩, fun v w hv hw => ?_⟩
    have hv0 : v = 0 := by
      by_contra h
      exact ((pointMetric H).pos v h).ne' (hv v (Subsingleton.elim (α := PointE) _ _))
    subst hv0
    exact (LinearMap.map_zero₂ (pointMetric H).form w).trans (by rw [map_zero]; exact (inner_zero_left _).symm)

end CartanDetection
