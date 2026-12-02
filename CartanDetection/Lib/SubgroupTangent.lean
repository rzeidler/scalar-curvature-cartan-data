module
public import CartanDetection.Lib.Roots
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-! Relate the velocity-span definition of Lie(T) to the differential of the subgroup
inclusion. In particular its dimension is the one in the closed-subgroup theorem. -/
@[expose] public section
noncomputable section
open Manifold TauCeti.Lie
open scoped ContDiff Manifold
namespace CartanDetection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable (H : CompactLie) (T : Subgroup H.G)
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (d : EmbeddedLieSubgroupData (model H.E) T F)

theorem subgroupLie_eq_range :
    letI := d.chartedSpace
    subgroupLie H T = LinearMap.range (mfderiv (model F) (model H.E) T.subtype 1).toLinearMap := by
  let := d.chartedSpace
  let := d.lieGroup
  let := FiniteDimensional.completeSpace ℝ F
  let ι : T → H.G := Subtype.val
  let D : F →L[ℝ] H.E := mfderiv (model F) (model H.E) ι 1
  change subgroupLie H T = LinearMap.range D.toLinearMap
  have chain (δ : ℝ → T) (hδ : ContMDiff (model ℝ) (model F) ∞ δ) (h0 : δ 0 = 1) :
      mfderiv (model ℝ) (model H.E) (ι ∘ δ) 0 1 =
        D (mfderiv (model ℝ) (model F) δ 0 1) :=
    mfderiv_comp_apply_of_eq _ (d.contMDiff_subtypeVal.mdifferentiable (by simp) _)
      (hδ.mdifferentiable (by simp) _) h0 _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨γ, h0, hT, hγ, hv⟩
    let δ (t : ℝ) : T := ⟨γ t,hT t⟩
    have hs : ContMDiff (model ℝ) (model F) ∞ δ :=
      d.isSmoothEmbedding_subtypeVal.contMDiff_iff_comp.mpr hγ
    exact ⟨_, (chain δ hs (Subtype.ext h0)).symm.trans hv⟩
  · rintro _ ⟨w, rfl⟩
    let δ (t : ℝ) := mulInvariantExp (I := model F) (G := T) (t • w)
    have h0 : δ 0 = 1 := by simp only [δ, zero_smul]; exact mulInvariantExp_zero
    have hs : ContMDiff (model ℝ) (model F) ∞ δ := contMDiff_mulInvariantExp_smul w
    have hd : (mfderiv (model ℝ) (model F) δ 0 1 : F) = w := by
      have he := (hasMFDerivAt_mulInvariantExp_smul_zero (I := model F) (G := T) w).mfderiv
      exact (DFunLike.congr_fun he 1).trans (one_smul ℝ w)
    apply Submodule.subset_span
    exact ⟨ι ∘ δ, congrArg ι h0, fun t => (δ t).prop, d.contMDiff_subtypeVal.comp hs,
      (chain δ hs h0).trans (congrArg D hd)⟩

include d in
theorem finrank_subgroupLie : Module.finrank ℝ (subgroupLie H T) = Module.finrank ℝ F := by
  let := d.chartedSpace
  let D : F →ₗ[ℝ] H.E := (mfderiv (model F) (model H.E) T.subtype 1).toLinearMap
  have hinj : Function.Injective D := d.injective_mfderiv_subtypeVal 1
  rw [subgroupLie_eq_range H T d]
  exact LinearMap.finrank_range_of_inj (f := D) hinj

theorem quotient_finrank_add (hc : IsClosed (T : Set H.G)) :
    Module.finrank ℝ (Subgroup.QuotientModelSpace (model H.E) T) +
      Module.finrank ℝ (subgroupLie H T) = H.dim := by
  rw [finrank_subgroupLie H T (EmbeddedLieSubgroupData.ofIsClosed (I := model H.E) hc)]
  exact Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup (model H.E) T hc

end CartanDetection
