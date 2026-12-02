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

theorem liftedFixed_orbit_mem_poles (g : X.liftedFixed p) : X.liftedOrbit p g ∈ X.poles p := by
  let a := g.val.proj.val
  have hfix := (X.isometryInvolution_fixed p g.val.proj).mp
    ((X.proj_liftedInvolution p g.val).symm.trans (congrArg TauCeti.UniversalCover.proj g.prop))
  have hc := (Subgroup.mem_centralizer_singleton_iff.mp hfix).eq
  change X.reflection (a p) = X.reflection p
  ext x
  obtain ⟨y,rfl⟩ := a.surjective x
  exact (X.map_reflection a p y).symm.trans (DFunLike.congr_fun hc y)

/-- No compactness of the universal covering group is needed to make the remaining
component obstruction finite. -/
theorem liftedStabilizer_finiteIndex : ((X.liftedStabilizer p).subgroupOf (X.liftedFixed p)).FiniteIndex := by
  classical
  let K := (X.liftedStabilizer p).subgroupOf (X.liftedFixed p)
  let F (u : X.liftedFixed p ⧸ K) : X.poles p := ⟨_, X.liftedFixed_orbit_mem_poles p u.out⟩
  have hF : Function.Injective F := by
    intro a b h
    have h' : X.liftedOrbit p a.out.val = X.liftedOrbit p b.out.val := congrArg Subtype.val h
    have he : (QuotientGroup.mk a.out : X.liftedFixed p ⧸ K) = QuotientGroup.mk b.out :=
      QuotientGroup.eq.mpr ((X.liftedOrbit_fiber p _ _).mp h')
    exact a.out_eq.symm.trans (he.trans b.out_eq)
  let : Finite (X.poles p) := (X.poles_finite p).to_subtype
  let : Finite (X.liftedFixed p ⧸ K) := Finite.of_injective F hF
  exact Subgroup.finiteIndex_of_finite_quotient

end CartanDetection.SymmetricSpace
