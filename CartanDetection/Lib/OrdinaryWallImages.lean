module
public import CartanDetection.Lib.WallImages
public import CartanDetection.Lib.PolarDimension
public import CartanDetection.Lib.AngularQuotient
public import CartanDetection.Lib.WallStabilizer
public import CartanDetection.Lib.NormalizedRoots

/-! Each actual nonconstant affine root wall has polar image of codimension
at least two: one dimension is lost along the radial hyperplane and another
in its common angular quotient. -/
@[expose] public section
noncomputable section
namespace CartanDetection.Helgason
open Manifold TauCeti TauCeti.Lie Module Set LieAlgebra ToralCartan
open scoped Manifold ContDiff Topology TensorProduct
variable (U : CompactLie) [SimplyConnectedSpace U.G]
    (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "L" => LeftInvariantDerivation (model U.E) U.G
local notation "P" => ToralSystemData.pairing (ordinaryRoots U s)

private theorem ordinary_witness (inv : Function.Involutive s) (Q : Set (ToralSpace U s)) (i : (ordinaryRoots U s).index)
    (hQ : ∀ x ∈ Q, lieMap s x.val = -x.val ∧ ∃ k : ℤ, 2 * (P).root' i x = k)
    (u : ToralSpace U s) (hu : lieMap s u.val = -u.val) (hn : (P).root' i u ≠ 0) :
    ∃ y : L, lieMap s y = y ∧ ⁅u.val,y⁆ ≠ 0 ∧ ∀ x ∈ Q, Ad (I := model U.E) (lieExp ((2 : ℝ) • x.val)) y = y := by
  let T := ambientTorus U s
  let H := realTorus U T
  have hT := ambientTorus_maximal U s
  letI := hT.isTorus.isMulCommutative
  letI := torus_isCartan U T hT
  letI : FiniteDimensional ℝ L := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := (isKilling_baseChange_iff ℝ ℂ L).mpr U.isKilling
  let B := exists_isSymm_bilinForm_Ad_invariant (I := model U.E) (G := U.G)
  exact common_wall_stabilizer U s H B.choose B.choose_spec.1 B.choose_spec.2.1 (lieInvariant_of_isInvariantForm B.choose_spec.2.2) inv Q i hQ u hu hn

abbrev WallSet (i : (ordinaryRoots U s).index) (k : ℤ) := {x : radialDirections U s | 2 * restriction U s P i x = k}

theorem flat_lie_mem (v : radialDirections U s) : (flatInTorus U s v).val ∈ radialSpace U s := by
  obtain ⟨w,hw,he⟩ := v.prop; change tangentCoords U w = v.val at he
  change (tangentCoords U).symm v.val ∈ _; rwa [← he,LinearEquiv.symm_apply_apply]

theorem flat_lie_exp (v : radialDirections U s) : lieExp (flatInTorus U s v).val = expV U v.val := by
  rw [lieExp_eq_mulInvariantExp]; change expV U (leftInvariantDerivationEquivGroupLieAlgebra _ _) = _
  rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_apply]; exact congrArg (expV U) ((tangentCoords U).apply_symm_apply v.val)

set_option maxHeartbeats 2600000 in
/-- Thinness of one wall in the actual polar coordinates, with arbitrary
integer level (including the internal walls at level zero). -/
theorem ordinary_wall_thin (inv : Function.Involutive s) (i : (ordinaryRoots U s).index) (k : ℤ)
    (hn : restriction U s P i ≠ 0) : letI := Subgroup.quotientChartedSpaceOfIsClosed (model U.E) (fixedClosed U s)
    ThinInCharts (QuotientModel U s) (polar U s (radialDirections U s) '' (univ ×ˢ WallSet U s i k)) := by
  letI := Subgroup.quotientChartedSpaceOfIsClosed (model U.E) (fixedClosed U s)
  let d := fixedData U s
  letI : ChartedSpace (fixedModel U s) (fixed U s) := d.chartedSpace
  letI : LieGroup (model (fixedModel U s)) ∞ (fixed U s) := d.lieGroup
  let a := radialSpace U s
  let α := radialDirections U s
  let r := restriction U s P i
  let j := flatInTorus U s
  let W := WallSet U s i k
  have hr : ∃ u, r u ≠ 0 := by by_contra! hh; apply hn; exact LinearMap.ext hh
  obtain ⟨u,hu⟩ := hr
  have hneg (v : α) := (radialSpace_maximal U s).prop.1 _ (flat_lie_mem U s v)
  let Q := j '' W
  obtain ⟨y,hy,hny,hcy⟩ := ordinary_witness U s inv Q i (by
    rintro _ ⟨v,hv,rfl⟩; exact ⟨hneg v,k,hv⟩) (j u) (hneg u) hu
  let D := (fun x : ToralSpace U s => (2 : ℝ) • x.val) '' Q
  let Z := relativeCentralizer U (fixed U s) (lieExp '' D)
  have hD : D ⊆ a := by rintro _ ⟨_,⟨v,_,rfl⟩,rfl⟩; exact a.smul_mem _ (flat_lie_mem U s v)
  have hlt := angular_dim_lt U d a D hD y ((mem_fixedLie U s y).mpr hy) (by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩; exact hcy x hx) ⟨_,flat_lie_mem U s u,hny⟩
  have hdim := angular_dim_add_flat U s d
  rw [← quotient_dim_eq_negative U s inv] at hdim
  have hα : finrank ℝ a = finrank ℝ α := (Submodule.equivMapOfInjective _ (tangentCoords U).injective a).finrank_eq
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (f := r) hn
  let b := (((k:ℝ)/2) / (r u)) • u
  have hb : r b = (k:ℝ)/2 := by dsimp [b]; rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hu]
  let v (z : r.ker) : α := b + z.val
  have hv (z : r.ker) : v z ∈ W := by change 2 * r (b+z.val) = _; rw [map_add,hb,LinearMap.mem_ker.mp z.prop]; ring
  let J := (lieSubalgebraOfSubgroup (I := model U.E) (ambientTorus U s)).toSubmodule.subtype.comp j
  let ψ (z : r.ker) : L := J (v z)
  have ht := thin_polar_wall U s ψ (J.toContinuousLinearMap.contDiff.comp (contDiff_const.add r.ker.subtype.toContinuousLinearMap.contDiff)) (fun z => hneg (v z)) Z
    (relativeCentralizer_closed U _ _) (fun m z => (Subgroup.mem_centralizer_iff.mp m.prop _ ⟨_,⟨_,⟨v z,hv z,rfl⟩,rfl⟩,rfl⟩).symm) (by
      change finrank ℝ (Subgroup.QuotientModelSpace (model (fixedModel U s)) Z) + finrank ℝ r.ker + 1 < _
      have ht' := Nat.add_lt_add_right hlt (finrank ℝ a)
      rw [Nat.add_assoc,hker,← hα]; exact lt_of_lt_of_eq ht' hdim)
  intro q; apply (ht q).mono
  apply Set.image_mono; apply Set.inter_subset_inter_right
  rintro _ ⟨⟨g,x⟩,⟨_,hx⟩,rfl⟩
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
  have hz : x-b ∈ r.ker := by rw [LinearMap.mem_ker,map_sub,hb]; change 2 * r x = (k:ℝ) at hx; linarith
  refine ⟨(g,⟨x-b,hz⟩),?_⟩
  rw [(polarData U s α).prop]
  change QuotientGroup.mk (g.val * lieExp (j (b+(x-b))).val) = _
  rw [add_sub_cancel,flat_lie_exp]

end CartanDetection.Helgason
