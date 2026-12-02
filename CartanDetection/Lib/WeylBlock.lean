module
public import CartanDetection.Lib.FixedTangent
public import CartanDetection.Lib.TwistedStabilizer
public import CartanDetection.Lib.OrthogonalDet
public import CartanDetection.Lib.IsotropyTorus

/-! The transverse linear block of the twisted Weyl map. Right trivialization
gives 1 − Ad(t)dσ on the orthogonal complement of Lie(T). Its determinant never
changes sign and is strictly positive at a square root of a torus generator. -/
@[expose] public section
noncomputable section
open Manifold TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection
namespace WeylBlock
variable {X : SymmetricSpace} (P : Presentation X)

def twist (t : TK P) : ContMDiffMonoidMorphism (model P.group.E) (model P.group.E) ∞ P.group.G P.group.G where
  toMonoidHom := (MulAut.conj (t : P.group.G)).toMonoidHom.comp P.sigma.toMonoidHom
  contMDiff_toFun := (contMDiff_const.mul P.sigmaSmooth).mul contMDiff_const

def A (t : TK P) : P.group.E →L[ℝ] P.group.E :=
  mfderiv (model P.group.E) (model P.group.E) (twist P t) 1

def fixedGroup (t : TK P) := (twist P t).toMonoidHom.eqLocus (MonoidHom.id _)

theorem mem_fixedGroup (t : TK P) (g : P.group.G) :
    g ∈ fixedGroup P t ↔ g * t * (P.sigma g)⁻¹ = t := by
  change (t : P.group.G) * P.sigma g * (t : P.group.G)⁻¹ = g ↔ _
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]

theorem torus_fixed (t : TK P) : torusLie P ≤ ((A P t).toLinearMap - LinearMap.id).ker := by
  refine le_trans ?_ (fixedTangent_eq P.group (twist P t)).le
  apply Submodule.span_mono
  rintro v ⟨γ, h0, hm, hs, he⟩
  refine ⟨γ, h0, fun s => ?_, hs, he⟩
  apply (mem_fixedGroup P t _).mpr
  let a : TK P := ⟨γ s, hm s⟩
  rw [show P.sigma (γ s) = γ s from isotropyTorus_fixed P a,
    show γ s * t = (t : P.group.G) * γ s from (isotropyTorus_comm P a t).eq, mul_inv_cancel_right]

theorem isometry (t : TK P) (v w : P.group.E) : P.B (A P t v) (A P t w) = P.B v w := by
  let c (g : P.group.G) := (t : P.group.G) * g * (t : P.group.G)⁻¹
  have hc : ContMDiff (model P.group.E) (model P.group.E) ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hd (u : P.group.E) : A P t u = mfderiv (model P.group.E) (model P.group.E) c 1
      (mfderiv (model P.group.E) (model P.group.E) P.sigma 1 u) :=
    mfderiv_comp_apply_of_eq _ (hc.mdifferentiable (by simp) _)
      (P.sigmaSmooth.mdifferentiable (by simp) _) (map_one P.sigma) _
  rw [hd, hd]
  exact (P.adInvariant t _ _).trans (P.sigmaInvariant _ _)

abbrev metric : LinearMap.BilinForm ℝ P.group.E := P.B
abbrev normal : Submodule ℝ P.group.E := (metric P).orthogonal (torusLie P)

def normalAction (t : TK P) : normal P →L[ℝ] normal P :=
  ((A P t).toLinearMap.restrict fun v hv u hu => by
    have h : A P t u = u := sub_eq_zero.mp (torus_fixed P t hu)
    exact ((congrArg (fun k => P.B k (A P t v)) h).symm.trans (isometry P t u v)).trans (hv u hu)
  ).toContinuousLinearMap

theorem det_nonneg (t : TK P) : 0 ≤ (1 - normalAction P t).det :=
  det_one_sub_nonneg ((metric P).restrict (normal P))
    (fun _ hv => P.posB _ (fun he => hv (Subtype.ext he))) _ (fun v => isometry P t v v)

theorem exists_pos : ∃ t : TK P, 0 < (1 - normalAction P t).det := by
  obtain ⟨t, ht⟩ := exists_square_generator P
  refine ⟨t, (det_nonneg P t).lt_of_ne' ?_⟩
  intro h
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
  have eqv : normalAction P t v = v := (sub_eq_zero.mp hv).symm
  have hF : fixedGroup P t = isotropyTorus P := by
    ext g
    exact (mem_fixedGroup P t g).trans (twistedStabilizer_eq P t ht g)
  have hm : (v : P.group.E) ∈ torusLie P := by
    rw [torusLie, ← hF, fixedGroup, fixedTangent_eq]
    exact sub_eq_zero.mpr (congrArg Subtype.val eqv)
  exact (P.posB _ (fun he => hv0 (Subtype.ext he))).ne' (v.prop v hm)

end WeylBlock
end CartanDetection
