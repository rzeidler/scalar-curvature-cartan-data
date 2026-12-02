module
public import CartanDetection.Lib.SmoothReflection
public import Mathlib.Topology.Algebra.Group.Subgroup
public import CartanDetection.Lib.PointSymmetry

/-! Transitivity of the identity isometry component by midpoint reflections. -/
@[expose] public section
noncomputable section
open Manifold Bundle Set TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace CartanDetection.SymmetricSpace
variable (X : SymmetricSpace)

theorem continuous_reflection_apply : Continuous (fun z : X.M × X.M => X.reflection z.1 z.2) :=
  X.contMDiff_reflection_apply.continuous

theorem continuous_reflection : Continuous X.reflection :=
  IsometryEquiv.continuous_iff.mpr fun _ => X.continuous_reflection_apply.comp
    (continuous_id.prodMk continuous_const)

/-- The compact connected transformation group used before passing to the simply
connected presentation. -/
def isomComponent := Subgroup.connectedComponentOfOne (X.M ≃ᵢ X.M)

instance : CompactSpace X.isomComponent :=
  isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact

instance : ConnectedSpace X.isomComponent :=
  isConnected_iff_connectedSpace.mp isConnected_connectedComponent

theorem transvection_mem (p m : X.M) : X.reflection m * (X.reflection p)⁻¹ ∈ X.isomComponent := by
  let f (a : X.M) := X.reflection a * (X.reflection p)⁻¹
  have hc : Continuous f := X.continuous_reflection.mul continuous_const
  have he : f p = 1 := mul_inv_cancel _
  exact (isConnected_range hc).isPreconnected.subset_connectedComponent
    (he ▸ mem_range_self p) (mem_range_self m)

theorem isomComponent_transitive (p q : X.M) : ∃ g : X.isomComponent, g.val p = q := by
  obtain ⟨m, hm⟩ := X.exists_reflection_apply_eq p q
  refine ⟨⟨_, X.transvection_mem p m⟩, ?_⟩
  rw [IsometryEquiv.mul_apply, show (X.reflection p)⁻¹ p = p from
    (X.reflection p).injective (by simp), hm]

end CartanDetection.SymmetricSpace
