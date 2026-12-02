module
public import CartanDetection.Lib.IsometryPair
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
public import TauCeti.AlgebraicTopology.UniversalCover.Compact
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Topology.Algebra.Group.Connected

/-! Lift the symmetric involution to the simply connected isometry covering group, and
identify the lifted stabilizer as the identity component of the fixed group. No
compactness of the covering group, or connectedness of its full fixed group, is used. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Set CategoryTheory
open scoped ContDiff Manifold Topology
namespace CartanDetection.SymmetricSpace
attribute [local instance] IsometryAtlas.charts
variable (X : SymmetricSpace) (p : X.M)

instance : LocallyPathConnectedSpace X.isomComponent :=
  (IsometryAtlas.I X X.inhabited.some).locallyPathConnectedSpace_of_chartedSpace _

instance : SemilocallySimplyConnectedSpace X.isomComponent :=
  (IsometryAtlas.I X X.inhabited.some).semilocallySimplyConnectedSpace _

abbrev liftedGroup := UniversalCover (1 : X.isomComponent)

theorem liftedLieGroup : LieGroup (IsometryAtlas.I X p) ∞ X.liftedGroup := by
  let := IsometryAtlas.lieGroup X p
  infer_instance

theorem liftedGroup_compact_iff : CompactSpace X.liftedGroup ↔ Finite (FundamentalGroup X.isomComponent 1) :=
  ⟨fun _ => UniversalCover.finite_fundamentalGroup_of_compactSpace _, fun _ =>
    UniversalCover.compactSpace_of_finite_fundamentalGroup _⟩

def endpoint : X.liftedGroup →ₜ* X.isomComponent where
  toFun := UniversalCover.proj
  map_one' := UniversalCover.proj_one
  map_mul' := UniversalCover.proj_mul
  continuous_toFun := UniversalCover.continuous_proj _

def twistedCover : X.liftedGroup →ₜ* X.isomComponent where
  toFun g := X.isometryInvolution p g.proj
  map_one' := (X.isometryInvolution p).map_one
  map_mul' g h := (X.isometryInvolution p).map_mul g.proj h.proj
  continuous_toFun := (X.isometryInvolution p).continuous.comp (UniversalCover.continuous_proj _)

theorem twistedCover_covering : IsCoveringMap (X.twistedCover p) :=
  (UniversalCover.isCoveringMap (1 : X.isomComponent)).homeomorph_comp (X.isometryInvolution p).toHomeomorph

def liftedInvolution : X.liftedGroup ≃ₜ* X.liftedGroup :=
  (X.twistedCover_covering p).continuousMulEquivUniversalCover

@[simp] theorem proj_liftedInvolution (g : X.liftedGroup) :
    (X.liftedInvolution p g).proj = X.isometryInvolution p g.proj :=
  by
    change ((X.twistedCover_covering p).continuousMulEquivUniversalCover g).proj = X.twistedCover p g
    rw [← UniversalCover.coe_projHom]
    exact (X.twistedCover_covering p).continuousMulEquivUniversalCover_apply_proj g

theorem liftedInvolution_square : Function.Involutive (X.liftedInvolution p) := by
  let s := X.liftedInvolution p
  have he : (UniversalCover.proj : X.liftedGroup → X.isomComponent) ∘ (s ∘ s) = UniversalCover.proj ∘ id :=
    funext fun g => (X.proj_liftedInvolution p (s g)).trans <| (congrArg (X.isometryInvolution p)
      (X.proj_liftedInvolution p g)).trans (X.isometryInvolution_square p g.proj)
  exact congrFun ((UniversalCover.isCoveringMap (1 : X.isomComponent)).eq_of_comp_eq
    (s.continuous.comp s.continuous) continuous_id he 1 (by simp))

theorem liftedInvolution_smooth : ContMDiff (IsometryAtlas.I X p) (IsometryAtlas.I X p) ∞
    (X.liftedInvolution p) := by
  apply UniversalCover.contMDiff_iff.mpr
  refine ⟨(X.liftedInvolution p).continuous, ?_⟩
  exact ((X.isometryInvolution_smooth p).comp (UniversalCover.contMDiff_proj _)).congr
    (X.proj_liftedInvolution p)

def liftedOrbit : C(X.liftedGroup,X.M) := (X.orbitMap p).comp X.endpoint.toContinuousMap

theorem liftedOrbit_smooth : ContMDiff (IsometryAtlas.I X p) (model X.E) ∞ (X.liftedOrbit p) :=
  (X.orbitMap_smooth p).comp (UniversalCover.contMDiff_proj _)

private theorem surj_comp {E F H K M N T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [TopologicalSpace T] [ChartedSpace H T] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace K N] {f : T → M} {g : M → N} {u : T}
    (hf : IsLocalDiffeomorphAt I I ∞ f u) (hg : MDifferentiableAt I J g (f u))
    (hs : Function.Surjective (mfderiv I J g (f u))) :
    Function.Surjective (mfderiv I J (g ∘ f) u) := by
  rw [mfderiv_comp u hg (hf.mdifferentiableAt (by simp))]
  exact hs.comp (hf.isInvertible_mfderiv (by simp)).bijective.surjective

theorem liftedOrbit_deriv_onto (u : X.liftedGroup) :
    Function.Surjective (mfderiv (IsometryAtlas.I X p) (model X.E) (X.liftedOrbit p) u) :=
  surj_comp (I := IsometryAtlas.I X p) (J := model X.E) (f := UniversalCover.proj) (g := X.orbitMap p)
    (UniversalCover.isLocalDiffeomorph_proj (1 : X.isomComponent) u)
    ((X.orbitMap_smooth p).mdifferentiable (by simp) u.proj) (X.surjective_orbitMap_deriv p u.proj)

theorem liftedOrbit_onto : Function.Surjective (X.liftedOrbit p) := fun q => by
  obtain ⟨g,hg⟩ := X.isomComponent_transitive p q
  obtain ⟨u,hu⟩ := UniversalCover.proj_surjective (x₀ := (1 : X.isomComponent)) g
  exact ⟨u,(congrArg (X.orbitMap p) hu).trans hg⟩

def liftedStabilizer : Subgroup X.liftedGroup := (X.isomStabilizer p).comap X.endpoint.toMonoidHom

theorem liftedOrbit_fiber (a b : X.liftedGroup) : X.liftedOrbit p a = X.liftedOrbit p b ↔
    a⁻¹ * b ∈ X.liftedStabilizer p := X.orbitMap_fiber p _ _

instance liftedStabilizer_pathConnected : PathConnectedSpace (X.liftedStabilizer p) := by
  let f := TopCat.ofHom X.endpoint.toContinuousMap (X := TopCat.of X.liftedGroup)
  have h : IsCoveringMap f := UniversalCover.isCoveringMap _
  exact X.fiber_pathConnected p (X.liftedOrbit p) (TauCeti.TopCat.serreFibrations.comp_mem f _
    h.mem_serreFibrations (X.orbitMap_serreFibration p)) ⟨1,rfl⟩

def liftedFixed : Subgroup X.liftedGroup := (X.liftedInvolution p).toMonoidHom.eqLocus (MonoidHom.id _)

theorem liftedStabilizer_le_fixed : X.liftedStabilizer p ≤ X.liftedFixed p := by
  let K := X.liftedStabilizer p
  let f (k : K) := X.liftedInvolution p k.val
  have hc : Continuous f := (X.liftedInvolution p).continuous.comp continuous_subtype_val
  have he : UniversalCover.proj ∘ f = UniversalCover.proj ∘ ((↑) : K → X.liftedGroup) := by
    funext k
    exact (X.proj_liftedInvolution p k).trans ((X.isometryInvolution_fixed p k.val.proj).mpr
      (X.stabilizer_le_centralizer p k.prop))
  have eq := (UniversalCover.isCoveringMap (1 : X.isomComponent)).eq_of_comp_eq hc continuous_subtype_val
    he 1 ((X.liftedInvolution p).map_one)
  exact fun g hg => congrFun eq (⟨g,hg⟩ : K)

/-- The identity component of the fixed group of the lifted involution, not (yet) the
whole fixed group, is precisely the stabilizer of p. -/
theorem liftedStabilizer_eq_fixedComponent : X.liftedStabilizer p =
    (Subgroup.connectedComponentOfOne (X.liftedFixed p)).map (X.liftedFixed p).subtype := by
  apply le_antisymm
  · intro g hg
    let i := Subgroup.inclusion (X.liftedStabilizer_le_fixed p)
    have hc : Continuous i := continuous_subtype_val.subtype_mk _
    exact ⟨_, (isConnected_range hc).isPreconnected.subset_connectedComponent
      (show 1 ∈ range i from ⟨1,map_one i⟩) (mem_range_self (⟨g,hg⟩ : X.liftedStabilizer p)),rfl⟩
  · let f : X.liftedFixed p →* X.reflectionCentralizer p :=
      (X.endpoint.toMonoidHom.comp (X.liftedFixed p).subtype).codRestrict _
        fun u => (X.isometryInvolution_fixed p u.val.proj).mp ((X.proj_liftedInvolution p u).symm.trans
          (congrArg UniversalCover.proj u.prop))
    have hc : Continuous f := (X.endpoint.continuous.comp continuous_subtype_val).subtype_mk _
    rintro _ ⟨u,hu,rfl⟩
    apply X.centralizerComponent_le_stabilizer p
    exact ⟨f u,Subgroup.map_connectedComponentOfOne_le hc (Subgroup.mem_map_of_mem f hu),rfl⟩

/-- Every deck transformation belongs to the lifted stabilizer. In particular the
lifted symmetric involution fixes the entire covering kernel pointwise. -/
theorem fixed_of_endpoint_eq_one {u : X.liftedGroup} (h : u.proj = 1) :
    X.liftedInvolution p u = u := X.liftedStabilizer_le_fixed p
      (show u.proj ∈ X.isomStabilizer p by rw [h]; exact (X.isomStabilizer p).one_mem)

/-- Effectivity: no nontrivial central isometry can fix p. Transitivity transports
that fixed point to every point of X. -/
theorem center_inf_stabilizer : Subgroup.center X.isomComponent ⊓ X.isomStabilizer p = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  ext q
  obtain ⟨b,hb⟩ := X.isomComponent_transitive p q
  have h := congrArg (fun k : X.isomComponent => k.val p) (Subgroup.mem_center_iff.mp hg.1 b)
  change b.val (g.val p) = g.val (b.val p) at h
  rw [show g.val p = p from hg.2, hb] at h
  exact h.symm

end CartanDetection.SymmetricSpace
