module
public import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Exponential.Classification
public import CartanDetection.Lib.PolarCoordinates
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula

/-! Relative centralizers inside the (possibly disconnected) fixed subgroup.
Enlarging the angular kernel on a wall strictly reduces the dimension of the
angular quotient; disconnected components do not enter the dimension count. -/
@[expose] public section
noncomputable section
namespace CartanDetection.Helgason
open Manifold Set TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff Topology
variable (U : CompactLie)
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "L" => LeftInvariantDerivation (model U.E) U.G

/-- Centralize a set in the ambient group, staying inside an embedded subgroup. -/
abbrev relativeCentralizer (K : Subgroup U.G) (S : Set U.G) := (Subgroup.centralizer S).comap K.subtype

theorem relativeCentralizer_closed (K : Subgroup U.G) (S : Set U.G) : IsClosed (relativeCentralizer U K S : Set K) :=
  (Set.isClosed_centralizer S).preimage continuous_subtype_val

theorem Ad_fixed_iff (g : U.G) (v : L) : Ad (I := model U.E) g v = v ↔
    ∀ t : ℝ, g * lieExp (t • v) = lieExp (t • v) * g := by
  have hc (t : ℝ) : g * lieExp (t • v) * g⁻¹ = lieExp (t • Ad (I := model U.E) g v) := by rw [conj_lieExp,map_smul]
  constructor
  · intro h t; exact (mul_inv_eq_iff_eq_mul.mp ((hc t).trans (by rw [h])))
  · intro h; apply oneParameterSubgroup_injective (I := model U.E)
    ext t; obtain ⟨r,rfl⟩ := Multiplicative.ofAdd.surjective t
    rw [oneParameterSubgroup_apply,oneParameterSubgroup_apply,← hc,h,mul_inv_cancel_right]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Subgroup U.G} (d : EmbeddedLieSubgroupData (model U.E) K F)

/-- Characterize the native Lie algebra of the relative centralizer in ambient
adjoint coordinates, using the actual differential of the embedded inclusion. -/
theorem mem_relativeLie (S : Set U.G) : letI := d.chartedSpace; letI := d.lieGroup
    ∀ w : LeftInvariantDerivation (model F) K,
      w ∈ lieSubalgebraOfSubgroup (I := model F) (relativeCentralizer U K S) ↔
      ∀ g ∈ S, Ad (I := model U.E) g (d.lieMapSubtypeVal w) = d.lieMapSubtypeVal w := by
  let := d.chartedSpace; let := d.lieGroup; intro w
  rw [mem_lieSubalgebraOfSubgroup (relativeCentralizer_closed U K S)]
  have he (t : ℝ) : (lieExp (t • w) : K).val = lieExp (t • d.lieMapSubtypeVal w) := by
    rw [← d.subtypeVal_apply,map_lieExp,map_smul,d.lieMapSubtypeVal_apply]
  constructor
  · intro h g hg; apply (Ad_fixed_iff U g _).mpr
    intro t; rw [← he]; exact Subgroup.mem_centralizer_iff.mp (h t) g hg
  · intro h t; apply Subgroup.mem_centralizer_iff.mpr
    intro g hg; rw [Subgroup.coe_subtype,he]; exact (Ad_fixed_iff U g _).mp (h g hg) t

theorem Ad_flat_fixed_iff (a : Submodule ℝ L) (z : L) :
    (∀ g ∈ lieExp '' (a : Set L), Ad (I := model U.E) g z = z) ↔ ∀ x ∈ a, ⁅x,z⁆ = 0 := by
  constructor
  · intro h x hx
    have hc : (fun t : ℝ => Ad (I := model U.E) (lieExp (t • x)) z) = fun _ => z :=
      funext fun t => h _ ⟨_,a.smul_mem t hx,rfl⟩
    have hd := hasDerivAt_Ad_lieExp_smul_apply_zero x z
    rw [hc] at hd; exact hd.unique (hasDerivAt_const _ _)
  · rintro h _ ⟨x,hx,rfl⟩; exact Ad_lieExp_apply_eq_self_of_lie_eq_zero (h x hx)

variable (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
abbrev fixedClosed : IsClosed (fixed U s : Set U.G) := isClosed_eq s.contMDiff_toFun.continuous continuous_id
abbrev fixedModel := (lieSubalgebraOfSubgroup (I := model U.E) (fixed U s)).toSubmodule
abbrev fixedData := EmbeddedLieSubgroupData.ofIsClosed (I := model U.E) (fixedClosed U s)

private theorem quotient_dim_lt {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (model E) ∞ G] [T2Space G]
    (M S : Subgroup G) (hm : IsClosed (M : Set G)) (hs : IsClosed (S : Set G))
    (hlt : (lieSubalgebraOfSubgroup (I := model E) M).toSubmodule < (lieSubalgebraOfSubgroup (I := model E) S).toSubmodule) :
    finrank ℝ (Subgroup.QuotientModelSpace (model E) S) < finrank ℝ (Subgroup.QuotientModelSpace (model E) M) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation (model E) G) := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have ht := Submodule.finrank_lt_finrank_of_lt hlt
  have h₁ := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup (model E) M hm
  have h₂ := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup (model E) S hs
  omega

/-- Strict reduction of angular dimension as soon as one fixed-group
infinitesimal direction stabilizes the wall but not the full flat. -/
theorem angular_dim_lt (a : Submodule ℝ L) (Q : Set L) (hq : Q ⊆ a)
    (y : L) (hky : y ∈ lieSubalgebraOfSubgroup (I := model U.E) K) (hc : ∀ g ∈ lieExp '' Q, Ad (I := model U.E) g y = y)
    (hn : ∃ u ∈ a, ⁅u,y⁆ ≠ 0) : letI := d.chartedSpace; letI := d.lieGroup
    finrank ℝ (Subgroup.QuotientModelSpace (model F) (relativeCentralizer U K (lieExp '' Q))) <
    finrank ℝ (Subgroup.QuotientModelSpace (model F) (relativeCentralizer U K (lieExp '' (a : Set L)))) := by
  let := d.chartedSpace; let := d.lieGroup
  let S := relativeCentralizer U K (lieExp '' Q)
  let M := relativeCentralizer U K (lieExp '' (a : Set L))
  let J := model F
  have hMS : M ≤ S := Subgroup.comap_mono (Subgroup.centralizer_le (Set.image_mono hq))
  obtain ⟨w,hw⟩ := d.lieEquivLieSubalgebraOfSubgroup.surjective ⟨y,hky⟩
  have hw' : d.lieMapSubtypeVal w = y := (d.lieEquivLieSubalgebraOfSubgroup_apply w).symm.trans (congrArg Subtype.val hw)
  have hwS : w ∈ lieSubalgebraOfSubgroup (I := J) S := (mem_relativeLie U d _ w).mpr (hw' ▸ hc)
  have hwM : w ∉ lieSubalgebraOfSubgroup (I := J) M := by
    intro h; obtain ⟨u,hu,hne⟩ := hn
    apply hne; apply (Ad_flat_fixed_iff U a y).mp _ u hu
    simpa only [hw'] using (mem_relativeLie U d _ w).mp h
  have hlt : (lieSubalgebraOfSubgroup (I := J) M).toSubmodule < (lieSubalgebraOfSubgroup (I := J) S).toSubmodule :=
    lt_of_le_not_ge (lieSubalgebraOfSubgroup_mono hMS) (fun h => hwM (h hwS))
  exact quotient_dim_lt (E := F) M S (relativeCentralizer_closed U K _) (relativeCentralizer_closed U K _) hlt

end CartanDetection.Helgason
