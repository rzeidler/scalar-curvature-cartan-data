module
public import CartanDetection.Lib.InvariantCovector
public import TauCeti.Geometry.Lie.Faithfulness
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import CartanDetection.Lib.LiftedPair

/-! There are no nontrivial continuous real characters of the lifted isometry group.
The antisymmetric part factors through the compact Cartan image, hence vanishes. The
remaining, invariant differential vanishes by effectivity. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Set
open scoped Manifold ContDiff
namespace CartanDetection.SymmetricSpace
variable (X : SymmetricSpace) (p : X.M)
attribute [local instance] IsometryAtlas.charts IsometryAtlas.lieGroup liftedLieGroup
local notation "JG" => IsometryAtlas.I X p
local notation "V" => CompactLie.E (X.actingGroup p)

theorem realCharacter_invariant (f : X.liftedGroup →ₜ* Multiplicative ℝ) (g : X.liftedGroup) :
    f (X.liftedInvolution p g) = f g := by
  let F (x : X.M) : ℝ := (f ((X.liftedCartan p).val x)).toAdd
  let u (a : X.liftedGroup) : ℝ := (f a).toAdd
  have h (a) : F (X.liftedOrbit p a) = u a - u (X.liftedInvolution p a) := by
    change (f ((X.liftedCartan p).val _)).toAdd = _
    rw [(X.liftedCartan p).prop.2,map_mul,map_inv]; rfl
  have hF : Continuous F := f.continuous.comp (X.liftedCartan p).prop.1.continuous
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨X.inhabited.some,mem_univ _⟩ hF.continuousOn
  obtain ⟨a,rfl⟩ := X.liftedOrbit_onto p x
  have le (b : X.liftedGroup) : u b ≤ u (X.liftedInvolution p b) := by
    have hle : F (X.liftedOrbit p (b*a)) ≤ F (X.liftedOrbit p a) := hx (mem_univ _)
    have add (j k : X.liftedGroup) : u (j*k) = u j + u k := congrArg Multiplicative.toAdd (f.map_mul j k)
    simp only [h,map_mul,add] at hle
    linarith
  change u (X.liftedInvolution p g) = u g
  exact le_antisymm (by simpa only [X.liftedInvolution_square p g] using le (X.liftedInvolution p g)) (le g)

section General
variable {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [LieGroup I ∞ G]
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Differentiate the invariance of a smooth character under a smooth endomorphism. -/
theorem char_deriv_fixed (f : G →ₜ* Multiplicative ℝ) (hs : ContMDiff I (model ℝ) ∞ f) (s : G →* G)
    (ht : ContMDiff I I ∞ s) (h : ∀ a, f (s a) = f a) (v : E) :
    (show ℝ from mfderiv I (model ℝ) f 1 (mfderiv I I s 1 v)) = mfderiv I (model ℝ) f 1 v := by
  have hc := mfderiv_comp_apply_of_eq 1 (hs.mdifferentiable (by simp) 1) (ht.mdifferentiable (by simp) 1) s.map_one v
  exact hc.symm.trans (DFunLike.congr_fun (mfderiv_congr (I := I) (I' := model ℝ) (funext h : f ∘ s = f)) v)

/-- A smooth character with zero derivative at the identity is trivial. -/
theorem char_trivial_of_deriv [PreconnectedSpace G] (f : G →ₜ* Multiplicative ℝ)
    (hs : ContMDiff I (model ℝ) ∞ f) (hzero : ∀ v : E, (show ℝ from mfderiv I (model ℝ) f 1 v) = 0) : f = 1 := by
  let F : ContMDiffMonoidMorphism I (model ℝ) ∞ G (Multiplicative ℝ) := ⟨f.toMonoidHom,hs⟩
  let Z : ContMDiffMonoidMorphism I (model ℝ) ∞ G (Multiplicative ℝ) := ⟨1,contMDiff_const⟩
  have he : F = Z := by
    apply lieMap_injective
    ext1 v
    let e := leftInvariantDerivationLieEquivGroupLieAlgebra (ContMDiffMul.isInteriorPoint
      (I := model ℝ) (n := ∞) (by simp) (1 : Multiplicative ℝ))
    apply e.injective
    refine (leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap F v).trans (Eq.trans ?_ (leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap Z v).symm)
    change (show ℝ from mfderiv I (model ℝ) f 1 _) = mfderiv I (model ℝ) (fun _ : G => (1 : Multiplicative ℝ)) 1 _
    rw [mfderiv_const]; exact hzero _
  exact DFunLike.ext _ _ (fun a => DFunLike.congr_fun he a)

end General

include p in
theorem lifted_realCharacter_trivial (f : X.liftedGroup →ₜ* Multiplicative ℝ) : f = 1 := by
  have hs := contMDiff_of_continuous_monoidHom (I := JG) (I' := model ℝ) f f.continuous
  let l : Module.Dual ℝ V := (mfderiv JG (model ℝ) f 1).toLinearMap
  have hzero : l = 0 := X.lifted_invariant_covector_zero p l
    (fun g v => char_deriv_fixed f hs (MulAut.conj g).toMonoidHom
      ((contMDiff_const.mul contMDiff_id).mul contMDiff_const) (fun a => by change f (g*a*g⁻¹) = _; simp) v)
    (char_deriv_fixed f hs (X.liftedInvolution p).toMonoidHom (X.liftedInvolution_smooth p) (X.realCharacter_invariant p f))
  exact char_trivial_of_deriv f hs (fun v => LinearMap.congr_fun hzero v)

end CartanDetection.SymmetricSpace
