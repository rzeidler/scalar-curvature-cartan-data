module
public import CartanDetection.Lib.TwistedMap
import TauCeti.Geometry.Manifold.RegularValue
public import CartanDetection.Lib.WeylBlock
public import CartanDetection.Lib.SubgroupTangent

/-! A regular point of the twisted Weyl map, obtained without root multiplicity calculations.
In right-translated target coordinates the flag directions give 1 − Ad(t)dσ and the
torus directions give Lie(T). At a square generator these span the target. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection
namespace WeylBlock
variable {X : SymmetricSpace} (P : Presentation X)

/-- Linearize g ↦ g t σ(g)⁻¹ t⁻¹ at the identity. -/
theorem derivative_slice (t : TK P) (v : P.group.E) :
    mfderiv (model P.group.E) (model P.group.E) (fun g : P.group.G => g * (twist P t g)⁻¹) 1 v =
      v - A P t v := by
  let I := model P.group.E
  let f := twist P t
  let y (g : P.group.G) := (f g)⁻¹
  have hf := f.contMDiff_toFun.mdifferentiable (by simp)
  have hy : MDifferentiable I I y := (f.contMDiff_toFun.inv).mdifferentiable (by simp)
  have hd : mfderiv I I y 1 v = -(A P t v) :=
    (mfderiv_comp_apply_of_eq (g := Inv.inv) (1 : P.group.G)
      ((contMDiff_inv I 1).mdifferentiable (by simp) _) (hf 1) (map_one f) v).trans
      (GroupLieAlgebra.mfderiv_inv_one_apply _)
  have hpair := mfderiv_prodMk (mdifferentiableAt_id (I := I) (x := (1 : P.group.G))) (hy 1)
  have hbase : (id (1 : P.group.G), y 1) = (1,1) := by simp [y]
  have h := mfderiv_comp_apply_of_eq (I := I) (I' := I.prod I) (I'' := I)
    (g := fun p : P.group.G × P.group.G => p.1 * p.2) 1
    ((contMDiff_mul I ∞).mdifferentiable (by simp) _) ((mdifferentiableAt_id.prodMk (hy 1))) hbase v
  refine h.trans ?_
  rw [hpair]
  have he : (mfderiv I I id (1 : P.group.G) v : P.group.E) = v := by rw [mfderiv_id]; rfl
  exact (mfderiv_mul_apply_one (I := I) (G := P.group.G) _ _).trans
    ((congrArg₂ (fun a b : P.group.E => a + b) he hd).trans (sub_eq_add_neg ..).symm)

abbrev torusModel := (lieSubalgebraOfSubgroup (I := model P.group.E) (isotropyTorus P)).toSubmodule
abbrev torusData := EmbeddedLieSubgroupData.ofIsClosed (I := model P.group.E) (FlagManifold.closedTorus P)

set_option maxHeartbeats 800000 in
theorem regularPoint_exists :
    letI := (torusData P).chartedSpace
    ∃ t : TK P, IsRegularPoint ((model (FlagManifold.E P)).prod (model (torusModel P)))
      (model P.group.E) (twistedWeylMap P).val ((1 : P.group.G),t) := by
  let d := torusData P
  let := d.chartedSpace
  let := d.lieGroup
  let I := model P.group.E
  let K := model (torusModel P)
  let J := (model (FlagManifold.E P)).prod K
  obtain ⟨t, ht⟩ := exists_pos P
  let base : Flag P × TK P := ((1 : P.group.G),t)
  let ψ := (twistedWeylMap P).val
  let F (x : Flag P × TK P) := ψ x * (t : P.group.G)⁻¹
  have hs : ContMDiff J I ∞ F := (twistedWeylMap_smooth P).mul contMDiff_const
  let D : _ →ₗ[ℝ] P.group.E := (mfderiv J I F base).toLinearMap
  have hu : torusLie P ≤ D.range := by
    rw [torusLie, subgroupLie_eq_range P.group _ d]
    rintro _ ⟨u, rfl⟩
    let c (s : TK P) : Flag P × TK P := ((1 : P.group.G),s*t)
    have hc : ContMDiff K J ∞ c := contMDiff_const.prodMk (contMDiff_id.mul contMDiff_const)
    have he : F ∘ c = (isotropyTorus P).subtype := by
      funext s
      change ψ ((1 : P.group.G),s*t) * _ = _
      rw [(twistedWeylMap P).prop]
      simp
    have hb : c 1 = base := by simp [c,base]
    have h := mfderiv_comp_apply_of_eq (f := c) (g := F) 1
      (hs.mdifferentiable (by simp) base) (hc.mdifferentiable (by simp) 1) hb u
    rw [he] at h
    exact ⟨_, h.symm⟩
  have hn : normal P ≤ D.range := by
    intro v hv
    let L := (1 - normalAction P t).toLinearMap
    have hi : Function.Injective L := LinearMap.ker_eq_bot.mp (by
      by_contra h
      exact ht.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h))
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hi) (⟨v,hv⟩ : normal P)
    let c (g : P.group.G) : Flag P × TK P := (g,t)
    have hc : ContMDiff I J ∞ c :=
      (Subgroup.isSubmersion_quotientMk (I := I) (FlagManifold.closedTorus P)).contMDiff.prodMk contMDiff_const
    have he : F ∘ c = fun g => g * (twist P t g)⁻¹ := by
      funext g
      change ψ (g,t) * _ = _
      rw [(twistedWeylMap P).prop]
      change _ = g * ((t : P.group.G) * P.sigma g * (t : P.group.G)⁻¹)⁻¹
      group
    have h := mfderiv_comp_apply_of_eq (f := c) (g := F) 1
      (hs.mdifferentiable (by simp) base) (hc.mdifferentiable (by simp) 1) (rfl : c 1 = base) w.val
    rw [he, derivative_slice] at h
    exact ⟨_, h.symm.trans (congrArg Subtype.val hw)⟩
  have hc : IsCompl (torusLie P) (normal P) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
      (show (metric P).IsSymm from ⟨P.symmB⟩).isRefl (by
        constructor <;> intro v hv <;> by_contra h
        all_goals exact (P.posB _ (fun he => h (Subtype.ext he))).ne' (hv v))
  have hr : IsRegularPoint J I F base := isRegularPoint_iff.mpr (LinearMap.range_eq_top.mp (top_unique
    (hc.sup_eq_top ▸ sup_le hu hn : ⊤ ≤ D.range)))
  let R : P.group.G ≃ₘ⟮I,I⟯ P.group.G :=
    { toEquiv := Equiv.mulRight (t : P.group.G)
      contMDiff_toFun := contMDiff_id.mul contMDiff_const
      contMDiff_invFun := contMDiff_id.mul contMDiff_const }
  have he : R ∘ F = ψ := by funext x; change ψ x * (t : P.group.G)⁻¹ * t = _; group
  refine ⟨t, he ▸ ?_⟩
  exact IsRegularPoint.comp (isRegularPoint_iff.mpr (R.isInvertible_mfderiv (by simp)).surjective) hr

end WeylBlock
end CartanDetection
