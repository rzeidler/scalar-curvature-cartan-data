module
public import CartanDetection.Lib.AngularQuotient
public import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.Geometry.Lie.Exponential.Classification
public import CartanDetection.Lib.WallStabilizer
public import CartanDetection.Lib.RadialTorus
public import CartanDetection.Lib.PolarCriterion

/-! Dimension of the polar parameter space. For a single regular radial
vector `h`, `ad h` interchanges the two eigenspaces. Its two off-diagonal
blocks have equal rank: on either image `ad h` is injective by skew symmetry.
The two kernels are the angular Lie stabilizer and the maximal flat. -/
@[expose] public section
noncomputable section
namespace CartanDetection.Helgason
open Manifold TauCeti TauCeti.Lie Module LieAlgebra Set
open scoped Manifold ContDiff Topology

private theorem block_le {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] E)
    (h : ∀ x, g (f x) = 0 → f x = 0) : finrank ℝ f.range ≤ finrank ℝ g.range := by
  let l := g.rangeRestrict.comp f.range.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := l)
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨_,⟨x,rfl⟩⟩ hw
  exact Subtype.ext (h x (congrArg Subtype.val hw))

variable (U : CompactLie) (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "L" => LeftInvariantDerivation (model U.E) U.G
local instance : FiniteDimensional ℝ L := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

theorem mem_fixedLie (v : L) : v ∈ fixedModel U s ↔ lieMap s v = v := by
  change v ∈ lieSubalgebraOfSubgroup (I := model U.E) (fixed U s) ↔ _
  rw [mem_lieSubalgebraOfSubgroup (fixedClosed U s)]
  constructor
  · intro h; apply oneParameterSubgroup_injective (I := model U.E)
    ext t; obtain ⟨r,rfl⟩ := Multiplicative.ofAdd.surjective t
    rw [oneParameterSubgroup_apply,oneParameterSubgroup_apply,← map_smul,← map_lieExp]; exact h r
  · intro h t; change s (lieExp (t • v)) = lieExp (t • v); rw [map_lieExp,map_smul,h]

abbrev negativeLie := Module.End.eigenspace (lieMap s).toLinearMap (-1)
theorem mem_negativeLie (v : L) : v ∈ negativeLie U s ↔ lieMap s v = -v := by simp [negativeLie,Module.End.mem_eigenspace_iff]

theorem quotient_dim_eq_negative (inv : Function.Involutive s) : finrank ℝ (QuotientModel U s) = finrank ℝ (negativeLie U s) := by
  have he : fixedModel U s = Module.End.eigenspace (lieMap s).toLinearMap 1 := by
    apply SetLike.ext; intro v; rw [mem_fixedLie,Module.End.mem_eigenspace_iff,one_smul]; rfl
  have h := isCompl_eigenspace_one_neg_one (by norm_num : IsUnit (2 : ℝ)) (T := (lieMap s).toLinearMap) (ToralCartan.lieMap_involutive U s inv)
  have h1 := Submodule.finrank_add_eq_of_isCompl h
  have h2 := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup (model U.E) (fixed U s) (fixedClosed U s)
  change finrank ℝ (QuotientModel U s) + finrank ℝ (fixedModel U s) = finrank ℝ U.E at h2
  rw [he] at h2
  have heq : finrank ℝ L = finrank ℝ U.E := finrank_leftInvariantDerivation_eq_modelVectorSpace BoundarylessManifold.isInteriorPoint
  change _ + finrank ℝ (negativeLie U s) = finrank ℝ L at h1
  omega

/-- Simultaneously compute the dimensions for any embedded coordinates on the
fixed subgroup. Using generic coordinates avoids reducing the closed subgroup
atlas during the linear algebra proof. -/
theorem angular_dim_add_flat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : EmbeddedLieSubgroupData (model U.E) (fixed U s) E) : letI := d.chartedSpace; letI := d.lieGroup
    finrank ℝ (Subgroup.QuotientModelSpace (model E) (relativeCentralizer U (fixed U s) (lieExp '' (radialSpace U s : Set L)))) +
      finrank ℝ (radialSpace U s) = finrank ℝ (negativeLie U s) := by
  let := d.chartedSpace; let := d.lieGroup
  let K := fixed U s
  let M := relativeCentralizer U K (lieExp '' (radialSpace U s : Set L))
  let ι := d.lieMapSubtypeVal
  let e := d.lieEquivLieSubalgebraOfSubgroup
  let a := radialSpace U s
  let p := negativeLie U s
  obtain ⟨h,hh,hreg⟩ := exists_regular_flat U s
  have hneg := (radialSpace_maximal U s).prop.1 _ hh
  let A := ad ℝ L h
  have hact (v : L) : lieMap s (A v) = -A (lieMap s v) := by change lieMap s ⁅h,v⁆ = _; rw [LieHom.map_lie,hneg,neg_lie]; rfl
  let f : LeftInvariantDerivation (model E) K →ₗ[ℝ] p := (A.comp ι.toLinearMap).codRestrict p fun w => by
    apply (mem_negativeLie U s _).mpr; change lieMap s (A (ι w)) = _
    rw [hact,(mem_fixedLie U s _).mp (d.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup w)]; rfl
  let g₀ : p →ₗ[ℝ] fixedModel U s := (A.comp p.subtype).codRestrict _ fun w => by
    apply (mem_fixedLie U s _).mpr; change lieMap s (A w.val) = _
    rw [hact,(mem_negativeLie U s _).mp w.prop,map_neg,neg_neg]; rfl
  let g := e.symm.toLinearMap.comp g₀
  have hg (v : p) : ι (g v) = A v.val := (d.lieEquivLieSubalgebraOfSubgroup_apply _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have hf (v) : (f v).val = A (ι v) := rfl
  obtain ⟨B,_,hp,hB⟩ := exists_isSymm_bilinForm_Ad_invariant (I := model U.E) (G := U.G)
  have hsq (v : L) (hv : A (A v) = 0) : A v = 0 := by
    by_contra hn; apply (hp _ hn).ne'
    exact (lieInvariant_of_isInvariantForm hB h v (A v)).trans (by change -(B v (A (A v))) = 0; rw [hv,map_zero,neg_zero])
  let : FiniteDimensional ℝ (LeftInvariantDerivation (model E) K) := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hfg := block_le f g (fun v hv => Subtype.ext (hsq (ι v) (by rw [← hf,← hg,hv,map_zero])))
  have hgf := block_le g f (fun v hv => d.injective_lieMapSubtypeVal (by
    change ι (g v) = ι 0; rw [hg,map_zero]; apply hsq
    have he := congrArg Subtype.val hv
    rwa [hf,hg] at he))
  have swap (x y : L) (hx : ⁅x,y⁆ = 0) : ⁅y,x⁆ = 0 := by rw [← lie_skew,hx,neg_zero]
  have hker : f.ker = (lieSubalgebraOfSubgroup (I := model E) M).toSubmodule := by
    ext w; rw [LinearMap.mem_ker]; change f w = 0 ↔ w ∈ lieSubalgebraOfSubgroup (I := model E) M
    rw [mem_relativeLie,Ad_flat_fixed_iff]
    rw [Subtype.ext_iff,hf]; change ⁅h,ι w⁆ = 0 ↔ ∀ x ∈ radialSpace U s, ⁅x,ι w⁆ = 0
    exact ⟨fun hw x hx => swap _ _ ((hreg _).mp (swap _ _ hw) x hx),fun hw => hw h hh⟩
  have hker' : g.ker = a.comap p.subtype := by
    ext v; change g v = 0 ↔ v.val ∈ a
    rw [← d.injective_lieMapSubtypeVal.eq_iff, hg,map_zero]
    exact ⟨fun he => mem_radial_of_commute U s ((mem_negativeLie U s _).mp v.prop) ((hreg _).mp (swap _ _ he)),
      fun hm => (radialSpace_maximal U s).prop.2 _ hh _ hm⟩
  have ha : a ≤ p := fun _ hv => (mem_negativeLie U s _).mpr ((radialSpace_maximal U s).prop.1 _ hv)
  have ha' := (Submodule.comapSubtypeEquivOfLe ha).finrank_eq
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  have h₃ := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup (model E) M (relativeCentralizer_closed U K _)
  have h₄ : finrank ℝ (LeftInvariantDerivation (model E) K) = finrank ℝ E := finrank_leftInvariantDerivation_eq_modelVectorSpace BoundarylessManifold.isInteriorPoint
  rw [hker,h₄] at h₁; rw [hker',ha'] at h₂
  change finrank ℝ (Subgroup.QuotientModelSpace (model E) M) + finrank ℝ a = finrank ℝ p
  change finrank ℝ (Subgroup.QuotientModelSpace (model E) M) + finrank ℝ (lieSubalgebraOfSubgroup (I := model E) M).toSubmodule = finrank ℝ E at h₃
  rw [show finrank ℝ (Subgroup.QuotientModelSpace (model E) M) = finrank ℝ f.range from Nat.add_right_cancel (h₃.trans h₁.symm),le_antisymm hfg hgf,h₂]

end CartanDetection.Helgason
