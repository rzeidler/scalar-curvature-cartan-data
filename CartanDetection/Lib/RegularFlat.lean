module
public import CartanDetection.Lib.RegularBox
public import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
public import CartanDetection.Lib.RegularCentralizer
public import CartanDetection.Lib.RadialOrbit

/-! Off the affine walls, the minus part of the Lie centralizer of a doubled
exponential recovers the maximal flat. Thus conjugacy by a fixed group element
between such exponentials forces that element to normalize the radial torus. -/
@[expose] public section
noncomputable section
namespace CartanDetection.Helgason
open Manifold TauCeti TauCeti.Lie Set ToralCartan LieAlgebra Filter
open scoped Manifold ContDiff Topology TensorProduct
variable (U : CompactLie) [SimplyConnectedSpace U.G]
    (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "L" => LeftInvariantDerivation (model U.E) U.G
local notation "P" => ToralSystemData.pairing (ordinaryRoots U s)

abbrev doubleExp (x : radialDirections U s) : U.G := lieExp ((2:ℝ) • (flatInTorus U s x).val)

theorem offWalls_open : IsOpen {x | OffWalls U s x} := by
  let J := {i : (ordinaryRoots U s).index // restriction U s P i ≠ 0}
  let f (i : J) (x : radialDirections U s) := 2 * restriction U s P i.val x
  have he : {x | OffWalls U s x} = ⋂ i : J, f i ⁻¹' (range ((↑) : ℤ → ℝ))ᶜ := by
    ext x; rw [mem_iInter]; constructor
    · intro h i ⟨k,hk⟩; exact h i.val i.prop k hk.symm
    · intro h i hi k hk; exact h ⟨i,hi⟩ ⟨k,Eq.symm hk⟩
  rw [he]; exact isOpen_iInter_of_finite fun i => Real.isClosed_range_intCast.isOpen_compl.preimage
    (continuous_const.mul (restriction U s P i.val).continuous_of_finiteDimensional)

private theorem ordinary_centralizer (a : Submodule ℝ (ToralSpace U s)) (x : a)
    (hreg : ∀ i, (∃ k : ℤ, 2 * (P).root' i x.val = k) → ∀ u : a, (P).root' i u.val = 0) (z : L) :
    Ad (I := model U.E) (lieExp ((2 : ℝ) • x.val.val)) z = z ↔ ∀ u : a, ⁅u.val.val,z⁆ = 0 := by
  let T := ambientTorus U s
  let H := realTorus U T
  have hT := ambientTorus_maximal U s
  letI := hT.isTorus.isMulCommutative
  letI := torus_isCartan U T hT
  letI : FiniteDimensional ℝ L := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := (isKilling_baseChange_iff ℝ ℂ L).mpr U.isKilling
  let B := exists_isSymm_bilinForm_Ad_invariant (I := model U.E) (G := U.G)
  exact regular_centralizer U H B.choose B.choose_spec.1 B.choose_spec.2.1 (lieInvariant_of_isInvariantForm B.choose_spec.2.2) a x hreg z

theorem offWalls_fixed_iff {x : radialDirections U s} (hx : OffWalls U s x) (z : L) (hz : lieMap s z = -z) :
    Ad (I := model U.E) (doubleExp U s x) z = z ↔ z ∈ radialSpace U s := by
  let j := flatInTorus U s
  have hreg (i) (hk : ∃ k : ℤ, 2 * (P).root' i (j x) = k) (u : j.range) : (P).root' i u.val = 0 := by
    obtain ⟨k,hk⟩ := hk
    have he : restriction U s P i = 0 := by by_contra hn; exact hx i hn k hk
    obtain ⟨v,hv⟩ := u.prop; rw [← hv]; exact DFunLike.congr_fun he v
  have h := ordinary_centralizer U s j.range ⟨j x,⟨x,rfl⟩⟩ hreg z
  refine h.trans ⟨fun hh => mem_radial_of_commute U s hz ?_,?_⟩
  · intro y hy
    let v : radialDirections U s := ⟨tangentCoords U y,⟨y,hy,rfl⟩⟩
    have he : (j v).val = y := (tangentCoords U).symm_apply_apply y
    have hh' := hh ⟨j v,⟨v,rfl⟩⟩
    change ⁅(j v).val,z⁆ = 0 at hh'; rw [he] at hh'; rw [← lie_skew,hh',neg_zero]
  · intro h u; obtain ⟨v,hv⟩ := u.prop; rw [← hv]; exact (radialSpace_maximal U s).prop.2 _ (flat_lie_mem U s v) _ h

private theorem transport_flat (k : fixed U s) (v w : radialDirections U s) (hv : OffWalls U s v) (hw : OffWalls U s w)
    (e : k.val * doubleExp U s v * k.val⁻¹ = doubleExp U s w) (z : L) (hz : z ∈ radialSpace U s) :
    Ad (I := model U.E) k.val z ∈ radialSpace U s := by
  have hn := (radialSpace_maximal U s).prop.1 _ hz
  have hneg : lieMap s (Ad k.val z) = -Ad k.val z := by rw [map_Ad,show s k.val = k.val from k.prop,hn,map_neg]
  apply (offWalls_fixed_iff U s hw _ hneg).mp
  rw [← e,Ad_mul,Ad_mul,Ad_inv]; simp only [LieEquiv.trans_apply,LieEquiv.symm_apply_apply,(offWalls_fixed_iff U s hv z hn).mpr hz]

theorem regular_conjugator_normalizes (k : fixed U s) {v w : radialDirections U s} (hv : OffWalls U s v) (hw : OffWalls U s w)
    (e : k.val * doubleExp U s v * k.val⁻¹ = doubleExp U s w) : k.val ∈ Subgroup.normalizer (radialTorus U s : Set U.G) := by
  let T := radialTorus U s
  have hconj (m : fixed U s) (v w : radialDirections U s) (hv : OffWalls U s v) (hw : OffWalls U s w)
      (e : m.val * doubleExp U s v * m.val⁻¹ = doubleExp U s w) (g : U.G) (hg : g ∈ T) : m.val*g*m.val⁻¹ ∈ T := by
    have he := (radialTorus_isTorus U s).image_lieExp_lieSubalgebraOfSubgroup (I := model U.E)
    change g ∈ (T : Set U.G) at hg; rw [← he] at hg; obtain ⟨z,hz,rfl⟩ := hg
    rw [conj_lieExp]; apply lieExp_mem_of_mem_lieSubalgebraOfSubgroup (radialTorus_isTorus U s).isClosed
    change _ ∈ (lieSubalgebraOfSubgroup (I := model U.E) (radialTorus U s)).toSubmodule
    rw [lie_radialTorus U s]
    exact transport_flat U s m v w hv hw e _ (lie_radialTorus U s ▸ hz)
  apply Subgroup.mem_set_normalizer_iff.mpr; intro g; constructor
  · exact hconj k v w hv hw e g
  · intro h; have ei : (k⁻¹).val * doubleExp U s w * (k⁻¹).val⁻¹ = doubleExp U s v := by rw [← e,Subgroup.coe_inv]; group
    simpa [mul_assoc] using hconj k⁻¹ w v hw hv ei _ h

/-- The centralizer of the radial torus is relatively open in its normalizer. -/
theorem eventually_centralizes : ∀ᶠ g : U.G in 𝓝 1,
    g ∈ Subgroup.normalizer (radialTorus U s : Set U.G) → g ∈ Subgroup.centralizer (radialTorus U s : Set U.G) := by
  let T := radialTorus U s
  let N := Subgroup.normalizer (T : Set U.G)
  let C := Subgroup.centralizer (T : Set U.G)
  have ho : IsOpen (C.subgroupOf N : Set N) := isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le (I := model U.E)
    (Set.isClosed_centralizer _) (Subgroup.isClosed_normalizer (radialTorus_isTorus U s).isClosed)
    ((radialTorus_isTorus U s).lieSubalgebraOfSubgroup_normalizer (I := model U.E)).le
  have h := ho.mem_nhds (show (1:N) ∈ C.subgroupOf N from one_mem _)
  rw [nhds_subtype,Filter.mem_comap] at h
  obtain ⟨V,hV,hsub⟩ := h
  exact mem_of_superset hV fun g hg hN => hsub (show (⟨g,hN⟩ : N) ∈ Subtype.val ⁻¹' V from hg)

end CartanDetection.Helgason
