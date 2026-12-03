module
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.GroupTheory.Index
public import CartanDetection.Lib.LiftedPair
public import CartanDetection.Lib.SmoothReflection

/-! The orbit of p under the *full* lifted fixed subgroup is finite. It lies among the
poles of p (points with the same point symmetry). At each such pole the differential of
the common reflection is minus the identity, so it has an isolated fixed point there. -/
@[expose] public section
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology
namespace CartanDetection.SymmetricSpace
variable (X : SymmetricSpace) (p : X.M)

def poles : Set X.M := X.reflection ⁻¹' {X.reflection p}

theorem poles_finite : (X.poles p).Finite := by
  have hc : IsClosed (X.poles p) := isClosed_singleton.preimage X.continuous_reflection
  have hd : IsDiscrete (X.poles p) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro y hy
    obtain ⟨U,hU,hyU,h⟩ := X.exists_open_reflection_fixed y
    refine ⟨U,hU,?_⟩
    ext z
    constructor
    · rintro ⟨hzU,hz⟩
      exact h z hzU <| (congrArg (fun s : X.M ≃ᵢ X.M => s z)
        ((show X.reflection y = X.reflection p from hy).trans (show X.reflection z = X.reflection p from hz).symm)).trans
          (X.reflection_fix z)
    · rintro rfl; exact ⟨hyU,hy⟩
  let : CompactSpace (X.poles p) := isCompact_iff_compactSpace.mp hc.isCompact
  let : DiscreteTopology (X.poles p) := isDiscrete_iff_discreteTopology.mp hd
  exact Set.finite_coe_iff.mp finite_of_compact_of_discrete

end CartanDetection.SymmetricSpace
