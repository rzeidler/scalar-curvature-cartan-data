module
public import CartanDetection.Lib.CentralFixed
public import TauCeti.Geometry.Lie.Functor
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import CartanDetection.Lib.LiftedCartan

/-! An invariant real period cannot have a nonzero infinitesimal character in the fixed
directions. The adjoint- and involution-invariant positive reference form identifies
such covectors with vectors. Their one-parameter groups would lie in the discrete
central fixed subgroup. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection.SymmetricSpace
section General
variable {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace H G] [LieGroup I ∞ G]
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

theorem eq_zero_of_central_fixed (s : G →* G) (hs : ContMDiff I I ∞ s)
    (hz : lieSubalgebraOfSubgroup (I := I) (Subgroup.center G ⊓ s.eqLocus (MonoidHom.id _)) = ⊥)
    (v : E) (hv : ∀ g : G, mfderiv I I (fun a => g*a*g⁻¹) 1 v = v)
    (hsv : mfderiv I I s 1 v = v) : v = 0 := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  let D := e.symm v
  have fix (f : G →* G) (h : ContMDiff I I ∞ f) (hf : mfderiv I I f 1 v = v) (t : ℝ) :
      f (lieExp (t • D)) = lieExp (t • D) := by
    let F : ContMDiffMonoidMorphism I I ∞ G G := ⟨f,h⟩
    have hd : lieMap F D = D := e.injective <| (leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap F D).trans <|
      (congrArg (mfderiv I I f 1) (e.apply_symm_apply v)).trans (hf.trans (e.apply_symm_apply v).symm)
    exact (map_lieExp F (t • D)).trans (congrArg lieExp ((map_smul (lieMap F) t D).trans (congrArg (t • ·) hd)))
  have hm : D ∈ lieSubalgebraOfSubgroup (I := I) (Subgroup.center G ⊓ s.eqLocus (MonoidHom.id _)) := by
    apply mem_lieSubalgebraOfSubgroup_of_forall
    intro t
    refine ⟨Subgroup.mem_center_iff.mpr fun g => ?_, fix s hs hsv t⟩
    have h := fix (MulAut.conj g).toMonoidHom ((contMDiff_const.mul contMDiff_id).mul contMDiff_const) (hv g) t
    exact mul_inv_eq_iff_eq_mul.mp h
  rw [hz, LieSubalgebra.mem_bot] at hm
  exact (e.apply_symm_apply v).symm.trans ((congrArg e hm).trans e.map_zero)

omit [FiniteDimensional ℝ E] in
/-- The metric dual of a covector fixed by an isometry is itself fixed. Testing the
squared length of the difference avoids choosing an inverse or an orthogonal basis. -/
theorem dual_fixed (b : LinearMap.BilinForm ℝ E) (hs : ∀ v w, b v w = b w v)
    (hp : ∀ v, v ≠ 0 → 0 < b v v) (v : E) (A : E → E) (hi : ∀ u, b (A u) (A u) = b u u)
    (hf : ∀ u, b v (A u) = b v u) : A v = v := by
  by_contra h
  have hpos := hp _ (sub_ne_zero.mpr h)
  simp only [map_sub,LinearMap.sub_apply,hi,hf,hs (A v) v] at hpos
  linarith

end General

variable (X : SymmetricSpace) (p : X.M)
attribute [local instance] IsometryAtlas.charts IsometryAtlas.lieGroup liftedLieGroup
local notation "JG" => IsometryAtlas.I X p
local notation "V" => CompactLie.E (X.actingGroup p)

theorem lifted_invariant_covector_zero (l : Module.Dual ℝ V)
    (ha : ∀ (g : X.liftedGroup) (u : V), l (mfderiv JG JG (fun a => g*a*g⁻¹) 1 u) = l u)
    (hs : ∀ u, l (X.sigmaD p u) = l u) : l = 0 := by
  obtain ⟨b,hb⟩ := X.exists_lifted_referenceMetric p
  let : NormedAddCommGroup (X.E × X.stabilizerLieModel p) := (X.actingGroup p).modelNorm
  let : NormedSpace ℝ (X.E × X.stabilizerLieModel p) := (X.actingGroup p).modelSpace
  let : FiniteDimensional ℝ (X.E × X.stabilizerLieModel p) := (X.actingGroup p).modelFinite
  let e := b.form.toDual (by
    constructor <;> intro v hv <;> by_contra h
    all_goals exact (b.pos v h).ne' (hv v))
  obtain ⟨v,hv⟩ := e.surjective l
  have he (u : V) : b.form v u = l u := LinearMap.congr_fun hv u
  have h (A : V → V) (hi : ∀ u, b.form (A u) (A u) = b.form u u) (hl : ∀ u, l (A u) = l u) :=
    dual_fixed (E := V) b.form b.symm b.pos v A hi (fun u => (he _).trans ((hl u).trans (he u).symm))
  have hz := eq_zero_of_central_fixed (I := JG) (X.liftedInvolution p).toMonoidHom
    (X.liftedInvolution_smooth p) (X.liftedCentralFixed_lieAlgebra p) v
    (fun g => h _ (fun u => b.inv g u u) (ha g)) (h _ (fun u => hb u u) hs)
  exact hv.symm.trans ((congrArg e hz).trans e.map_zero)

end CartanDetection.SymmetricSpace
