module
public import CartanDetection.Lib.TransgressionOdd
public import CartanDetection.CharacterClasses

/-! The logarithmic derivative `r⁻¹dr` of a smooth homomorphism `r` from a Lie group to the
endomorphisms of `V` is left-invariant: at `k` it is the differential of `r` at the identity
applied to the left-translated vector. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module
open scoped Manifold ContDiff
namespace CartanDetection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem logDerivative_apply (γ γi : EndMap I M V) (x : M) (v : Fin 1 → TangentSpace I x) :
    (logDerivative γ γi).1 x v = γi x * mvfderiv I γ x (v 0) := by
  rw [logDerivative, SmoothForm.cast_apply, SmoothForm.wedgeWith_flip,
    SmoothForm.wedgeWith_apply_zero_right, ofFunction_apply', d_ofFunction_apply]
  simp only [Nat.zero_mul, pow_zero, one_smul, ContinuousLinearMap.flip_apply, mulR_apply]
  rfl

end General

section Group
variable {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] {K : Type*} [Group K]
  [TopologicalSpace K] [ChartedSpace EK K] [IsManifold 𝓘(ℝ, EK) ∞ K] [LieGroup 𝓘(ℝ, EK) ∞ K]
variable (r : K →* (V →L[ℂ] V)) (hr : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, V →L[ℂ] V) ∞ r)
include hr

theorem mvfderiv_hom (k : K) (v : TangentSpace 𝓘(ℝ, EK) k) :
    mvfderiv 𝓘(ℝ, EK) r k v = r k * mvfderiv 𝓘(ℝ, EK) r 1
      (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EK) (fun h : K => k⁻¹ * h) k v) := by
  have hl : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EK) ∞ (fun h : K => k⁻¹ * h) :=
    contMDiff_const.mul contMDiff_id
  have he : (r : K → V →L[ℂ] V) = (fun A => mulR (r k) A) ∘ ((r : K → V →L[ℂ] V) ∘
      fun h : K => k⁻¹ * h) := by
    funext h
    change r h = r k * r (k⁻¹ * h)
    rw [← map_mul, mul_inv_cancel_left]
  have h2 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, EK)) (I' := 𝓘(ℝ, EK))
    (I'' := 𝓘(ℝ, V →L[ℂ] V)) (g := (r : K → V →L[ℂ] V)) (f := fun h : K => k⁻¹ * h) k
    (hr.mdifferentiable (by simp) _) (hl.mdifferentiable (by simp) _) (inv_mul_cancel k) v
  have h1 := mvfderiv_comp_apply_of_differentiableAt (I := 𝓘(ℝ, EK))
    (g := (r : K → V →L[ℂ] V) ∘ fun h : K => k⁻¹ * h) (φ := fun A => mulR (r k) A) (x := k)
    (mulR (r k)).differentiableAt
    ((hr.comp hl).mdifferentiable (by simp) k) v
  rw [← he] at h1
  rw [h1, (mulR (r k)).fderiv]
  exact congrArg (mulR (r k)) h2

theorem logDerivative_hom_apply (k : K) (v : Fin 1 → TangentSpace 𝓘(ℝ, EK) k) :
    (logDerivative (⟨r, hr⟩ : EndMap 𝓘(ℝ, EK) K V)
      (⟨fun k => r k⁻¹, hr.comp (contMDiff_inv _ _)⟩ : EndMap 𝓘(ℝ, EK) K V)).1 k v =
      mvfderiv 𝓘(ℝ, EK) r 1 (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EK) (fun h : K => k⁻¹ * h) k (v 0)) := by
  refine (logDerivative_apply _ _ k v).trans ?_
  change r k⁻¹ * mvfderiv 𝓘(ℝ, EK) r k (v 0) = _
  rw [mvfderiv_hom r hr, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

end Group

end CartanDetection
