module
public import CartanDetection.Lib.Roots
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.Functor

/-! The differential of a smooth homomorphism into a finite-dimensional algebra
takes the group bracket to the commutator. -/
@[expose] public section
noncomputable section
open Manifold TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection

theorem mfderiv_units_val {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (u : Rˣ) :
    mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) u = ContinuousLinearMap.id ℝ R := by
  have h : HasMFDerivAt 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) u (ContinuousLinearMap.id ℝ R) := by
    refine ⟨Units.continuous_val.continuousAt, ?_⟩
    have hev : ∀ᶠ r in nhds (u : R), writtenInExtChartAt 𝓘(ℝ, R) 𝓘(ℝ, R) u (Units.val : Rˣ → R) r = id r := by
      filter_upwards [Units.isOpen.mem_nhds u.isUnit] with r hr
      obtain ⟨v, rfl⟩ := hr
      have hl : (chartAt R u).symm (chartAt R u v) = v := (chartAt R u).left_inv (by simp [Units.chartAt_source])
      simp only [writtenInExtChartAt, extChartAt, PartialEquiv.coe_trans, ModelWithCorners.toPartialEquiv_coe,
        OpenPartialHomeomorph.toFun_eq_coe, PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_coe_symm,
        ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, id, chartAt_self_eq, OpenPartialHomeomorph.refl_apply]
      exact congrArg Units.val hl
    have hid : HasFDerivWithinAt (id : R → R) (ContinuousLinearMap.id ℝ R) (Set.range 𝓘(ℝ, R)) (u : R) :=
      (hasFDerivAt_id _).hasFDerivWithinAt
    exact hid.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) (hev.self_of_nhds)
  exact h.mfderiv

/-- The differential at the identity, with model-space types. -/
def homDifferential (H : CompactLie) {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (φ : H.G → R) : H.E →L[ℝ] R := mfderiv (model H.E) 𝓘(ℝ, R) φ 1

theorem homDifferential_bracket (H : CompactLie) {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] (φ : H.G →* R) (hφ : ContMDiff (model H.E) 𝓘(ℝ, R) ∞ φ) (x y : H.E) :
    homDifferential H φ (groupBracket H x y) =
      homDifferential H φ x * homDifferential H φ y - homDifferential H φ y * homDifferential H φ x := by
  let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  let ψ : ContMDiffMonoidMorphism (model H.E) 𝓘(ℝ, R) ∞ H.G Rˣ :=
    { toMonoidHom := φ.toHomUnits
      contMDiff_toFun := ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hφ }
  let L : H.E →L[ℝ] R := ψ.toMonoidHom.groupLieAlgebraMap (model H.E) 𝓘(ℝ, R)
  have key : homDifferential H φ = L := by
    have hc : (φ : H.G → R) = Units.val ∘ ψ := rfl
    have h1 : mfderiv (model H.E) 𝓘(ℝ, R) (φ : H.G → R) 1 =
        (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) (ψ 1)).comp (mfderiv (model H.E) 𝓘(ℝ, R) ψ 1) := by
      rw [hc]
      exact mfderiv_comp 1 ((Units.contMDiff_val (n := ∞)).mdifferentiable (by simp) _)
        (ψ.contMDiff_toFun.mdifferentiable (by simp) _)
    rw [mfderiv_units_val] at h1
    apply ContinuousLinearMap.ext
    intro v
    exact (DFunLike.congr_fun h1 v).trans (ψ.toMonoidHom.groupLieAlgebraMap_apply (model H.E) v).symm
  have h : L (groupBracket H x y) = _ := ψ.groupLieAlgebraMap_lie x y
  have hb := groupLieAlgebra_units_ad_apply (R := R) (L x) (L y)
  rw [key, ← hb]
  exact h

end CartanDetection
