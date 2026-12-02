module
public import TauCeti.Geometry.Lie.Subgroup.Center
public import CartanDetection.Lib.OrbitMetric
public import CartanDetection.Lib.ReflectionPoles
public import CartanDetection.Lib.SmoothReflection

/-! Effectivity separates central isometries by their value at one point. In particular
central isometries commuting with its reflection are finite. On the universal cover their
preimage is discrete; hence the fixed subgroup has no central Lie algebra direction. -/
@[expose] public section
noncomputable section
open Set TauCeti TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection.SymmetricSpace
variable (X : SymmetricSpace) (p : X.M)

abbrev centralFixed := Subgroup.center X.isomComponent ⊓ X.reflectionCentralizer p

theorem centralFixed_finite : Finite (X.centralFixed p) := by
  let f (a : X.centralFixed p) : X.poles p := ⟨a.val.val p,by
    change X.reflection (a.val.val p) = X.reflection p
    ext x
    obtain ⟨y,rfl⟩ := a.val.val.surjective x
    exact (X.map_reflection a.val.val p y).symm.trans
      (DFunLike.congr_fun (Subgroup.mem_centralizer_singleton_iff.mp a.prop.2).eq y)⟩
  let : Finite (X.poles p) := (X.poles_finite p).to_subtype
  apply Finite.of_injective f
  intro a b hab
  have h : a.val⁻¹*b.val ∈ X.isomStabilizer p :=
    (X.orbitMap_fiber p a.val b.val).mp (congrArg Subtype.val hab)
  have h' : a.val⁻¹*b.val ∈ Subgroup.center X.isomComponent ⊓ X.isomStabilizer p :=
    ⟨(Subgroup.center _).mul_mem ((Subgroup.center _).inv_mem a.prop.1) b.prop.1,h⟩
  rw [X.center_inf_stabilizer] at h'
  exact Subtype.ext (inv_mul_eq_one.mp h')

abbrev liftedCentralFixed := Subgroup.center X.liftedGroup ⊓ X.liftedFixed p

theorem endpoint_centralFixed (g : X.liftedCentralFixed p) : g.val.proj ∈ X.centralFixed p := by
  constructor
  · apply Subgroup.mem_center_iff.mpr
    intro h
    obtain ⟨u,rfl⟩ := UniversalCover.proj_surjective (x₀ := (1 : X.isomComponent)) h
    exact ((UniversalCover.proj_mul ..).symm.trans (congrArg UniversalCover.proj
      (Subgroup.mem_center_iff.mp g.prop.1 u))).trans (UniversalCover.proj_mul ..)
  · exact (X.isometryInvolution_fixed p _).mp <| (X.proj_liftedInvolution p g.val).symm.trans
      (congrArg UniversalCover.proj g.prop.2)

/-- A locally injective map into a finite Hausdorff set has discrete domain. -/
theorem discrete_of_finite_image {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T1Space B] {f : A → B} (hc : Continuous f) (hl : IsLocallyInjective f)
    {s : Set B} (hs : s.Finite) (hm : ∀ x, f x ∈ s) : DiscreteTopology A := by
  let := hs.to_subtype
  let F (x : A) : s := ⟨f x,hm x⟩
  have hF : Continuous F := hc.subtype_mk hm
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨U,hU,hx,hj⟩ := hl x
  have eq : U ∩ F ⁻¹' {F x} = {x} := by
    ext z
    exact ⟨fun ⟨hz,he⟩ => hj hz hx (congrArg Subtype.val he),by rintro rfl; exact ⟨hx,rfl⟩⟩
  exact eq ▸ hU.inter (hF.isOpen_preimage _ (isOpen_discrete _))

instance liftedCentralFixed_discrete : DiscreteTopology (X.liftedCentralFixed p) := by
  let f (a : X.liftedCentralFixed p) := a.val.proj
  have hcov := (UniversalCover.isCoveringMap (1 : X.isomComponent)).isLocalHomeomorph
  refine discrete_of_finite_image (f := f) (hcov.continuous.comp continuous_subtype_val) ?_
    (@Set.toFinite _ (X.centralFixed p) (X.centralFixed_finite p)) (X.endpoint_centralFixed p)
  intro x
  obtain ⟨U,hU,hx,hi⟩ := hcov.isLocallyInjective x.val
  exact ⟨Subtype.val ⁻¹' U,hU.preimage continuous_subtype_val,hx,fun a ha b hb h => Subtype.ext (hi ha hb h)⟩

attribute [local instance] IsometryAtlas.charts liftedLieGroup

theorem liftedCentralFixed_lieAlgebra :
    lieSubalgebraOfSubgroup (I := IsometryAtlas.I X p) (X.liftedCentralFixed p) = ⊥ := by
  apply lieSubalgebraOfSubgroup_eq_bot_of_isTotallyDisconnected
  let : DiscreteTopology ((X.liftedCentralFixed p : Set X.liftedGroup)) := X.liftedCentralFixed_discrete p
  exact totallyDisconnectedSpace_subtype_iff.mp inferInstance

end CartanDetection.SymmetricSpace
