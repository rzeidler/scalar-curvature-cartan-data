module
public import CartanDetection.Lib.SubgroupTangent
public import CartanDetection.Lib.TangentExp

/-! The fixed tangent vectors of a smooth homomorphism are exactly the Lie algebra of
its group of fixed points. This applies both to σ and to its twist by conjugation. -/
@[expose] public section
noncomputable section
open Manifold TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection
variable (H : CompactLie)
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

theorem fixedTangent_eq (f : ContMDiffMonoidMorphism (model H.E) (model H.E) ∞ H.G H.G) :
    subgroupLie H (f.toMonoidHom.eqLocus (MonoidHom.id _)) =
      (((mfderiv (model H.E) (model H.E) f (1 : H.G) : H.E →L[ℝ] H.E)).toLinearMap - LinearMap.id).ker := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨γ, h0, hfix, hs, rfl⟩
    have he : (f ∘ γ) = γ := funext hfix
    have hd := mfderiv_comp_apply_of_eq (I := model ℝ) (I' := (model H.E)) (I'' := (model H.E)) (g := (f : H.G → H.G)) 0
      (f.contMDiff_toFun.mdifferentiable (by simp) 1) (hs.mdifferentiable (by simp) 0) h0 (1 : ℝ)
    apply sub_eq_zero.mpr
    rw [he] at hd
    exact hd.symm
  · intro v hv
    have hfv : (mfderiv (model H.E) (model H.E) f 1 v : H.E) = v := sub_eq_zero.mp hv
    apply Submodule.subset_span
    refine ⟨fun t : ℝ => mulInvariantExp (I := (model H.E)) (G := H.G) (t • v), ?_, ?_,
      contMDiff_mulInvariantExp_smul v, ?_⟩
    · simp only [zero_smul]; exact mulInvariantExp_zero
    · intro t
      change f _ = _
      rw [map_tangentExp]
      let A : H.E →L[ℝ] H.E := mfderiv (model H.E) (model H.E) f 1
      exact congrArg (fun w : H.E => mulInvariantExp (I := model H.E) (G := H.G) w)
        ((A.map_smul t v).trans (congrArg (t • ·) hfv))
    · exact (DFunLike.congr_fun (hasMFDerivAt_mulInvariantExp_smul_zero
        (I := (model H.E)) (G := H.G) v).mfderiv 1).trans (one_smul ℝ v)

end CartanDetection
