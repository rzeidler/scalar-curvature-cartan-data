module
public import CartanDetection.Lib.WeylBlock
public import TauCeti.Geometry.Lie.Subgroup.Commutative
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import CartanDetection.Lib.FlagManifold
public import CartanDetection.Lib.TwistedStabilizer
public import CartanDetection.Lib.IsotropyTorus
public import CartanDetection.Lib.FixedTangent
public import CartanDetection.Lib.SubgroupTangent
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula

/-! The fixed Lie algebra 𝔨 and the Lie algebra of the maximal isotropy torus, in the
tangent coordinates at the identity: bracket closure, invariance of the presentation
metric, commutativity of the torus and the centralizer property. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

local notation "𝔤" => GroupLieAlgebra (model P.group.E) P.group.G

/-- σ as a bundled smooth morphism. -/
def sigmaMorphism : ContMDiffMonoidMorphism (model P.group.E) (model P.group.E) ∞ P.group.G P.group.G where
  toMonoidHom := P.sigma.toMonoidHom
  contMDiff_toFun := P.sigmaSmooth

/-- The differential of σ at the identity in model coordinates. -/
def dsigma : P.group.E →L[ℝ] P.group.E :=
  P.sigma.toMonoidHom.groupLieAlgebraMap (model P.group.E) (model P.group.E)

theorem dsigma_apply (x : P.group.E) :
    dsigma P x = mfderiv (model P.group.E) (model P.group.E) P.sigma 1 x :=
  P.sigma.toMonoidHom.groupLieAlgebraMap_apply (model P.group.E) x

theorem mem_sigmaEigenspace_one (x : P.group.E) : x ∈ sigmaEigenspace P 1 ↔ dsigma P x = x := by
  change dsigma P x - (1 : ℝ) • x = 0 ↔ _
  rw [one_smul, sub_eq_zero]

theorem isotropyLie_eq : subgroupLie P.group P.isotropy = sigmaEigenspace P 1 := by
  ext x
  rw [mem_sigmaEigenspace_one, dsigma_apply]
  have h := fixedTangent_eq P.group (sigmaMorphism P)
  change subgroupLie P.group P.isotropy = _ at h
  rw [h]
  exact sub_eq_zero

theorem torusLie_le : torusLie P ≤ sigmaEigenspace P 1 := by
  rw [← isotropyLie_eq]
  apply Submodule.span_mono
  rintro v ⟨γ, h0, hm, hs, he⟩
  exact ⟨γ, h0, fun s => isotropyTorus_fixed P ⟨γ s, hm s⟩, hs, he⟩

theorem dsigma_bracket (x y : P.group.E) :
    dsigma P (groupBracket P.group x y) = groupBracket P.group (dsigma P x) (dsigma P y) :=
  (sigmaMorphism P).groupLieAlgebraMap_lie (x : 𝔤) (y : 𝔤)

theorem bracket_mem_fixed (x y : P.group.E) (hx : x ∈ sigmaEigenspace P 1)
    (hy : y ∈ sigmaEigenspace P 1) : groupBracket P.group x y ∈ sigmaEigenspace P 1 := by
  rw [mem_sigmaEigenspace_one] at *
  rw [dsigma_bracket, hx, hy]

theorem groupBracket_skew (x y : P.group.E) :
    groupBracket P.group x y = -groupBracket P.group y x := by
  exact (lie_skew (L := 𝔤) x y).symm

theorem metric_bracket (x y z : P.group.E) :
    P.B (groupBracket P.group x y) z = P.B x (groupBracket P.group y z) := by
  let b : LinearMap.BilinForm ℝ 𝔤 := P.B
  have hi : b.lieInvariant 𝔤 := lieInvariant_of_adjoint_invariant (b := b.toContinuousBilinearMap)
    (fun g y z => by
      change P.B _ _ = P.B _ _
      have he (v : 𝔤) : adjointContinuousLinearMap (I := model P.group.E) g v =
          mfderiv (model P.group.E) (model P.group.E) (fun x => g * x * g⁻¹) 1 v :=
        (adjointContinuousLinearMap_apply g v).trans (DFunLike.congr_fun (mfderiv_congr
          (I := model P.group.E) (I' := model P.group.E)
          (funext (conjDiffeomorph_apply (I := model P.group.E) (n := 1) g))) v)
      rw [he, he]
      exact P.adInvariant g y z)
  have h1 : P.B (groupBracket P.group y x) z = -P.B x (groupBracket P.group y z) := hi y x z
  rw [groupBracket_skew]
  exact (LinearMap.map_neg₂ P.B _ _).trans (by rw [h1, neg_neg])

section Coordinates
variable (U : CompactLie)
local notation "LU" => LeftInvariantDerivation (model U.E) U.G

/-- The canonical Lie equivalence with the tangent space at the identity. -/
abbrev lieCoords : LU ≃ₗ⁅ℝ⁆ GroupLieAlgebra (model U.E) U.G :=
  leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := model U.E) (n := ∞) (by simp) (1 : U.G))

theorem lieExp_coords (X : LU) (s : ℝ) :
    lieExp (s • X) = mulInvariantExp (I := model U.E) (G := U.G) (s • (lieCoords U X : U.E)) := by
  rw [lieExp_eq_mulInvariantExp, ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  exact congrArg (fun v : U.E => mulInvariantExp (I := model U.E) (G := U.G) v)
    ((lieCoords U).map_smul s X)

/-- Coordinates of the Lie algebra of a closed subgroup are velocities of curves in it. -/
theorem lieCoords_mem_subgroupLie (T : Subgroup U.G) (hT : IsClosed (T : Set U.G)) (X : LU)
    (hX : X ∈ lieSubalgebraOfSubgroup (I := model U.E) T) :
    (lieCoords U X : U.E) ∈ subgroupLie U T := by
  have hm := (mem_lieSubalgebraOfSubgroup hT).mp hX
  let v : U.E := lieCoords U X
  apply Submodule.subset_span
  refine ⟨fun t : ℝ => mulInvariantExp (I := model U.E) (G := U.G) (t • v), ?_, ?_,
    contMDiff_mulInvariantExp_smul v, ?_⟩
  · simp only [zero_smul]; exact mulInvariantExp_zero
  · intro t; have h := hm t; rw [lieExp_coords] at h; exact h
  · exact (DFunLike.congr_fun (hasMFDerivAt_mulInvariantExp_smul_zero
      (I := model U.E) (G := U.G) v).mfderiv 1).trans (one_smul ℝ v)

/-- Conversely every such velocity comes from the Lie algebra of the closed subgroup. -/
theorem exists_lieCoords_of_mem_subgroupLie (T : Subgroup U.G) (hT : IsClosed (T : Set U.G))
    (v : U.E) (hv : v ∈ subgroupLie U T) :
    ∃ X ∈ lieSubalgebraOfSubgroup (I := model U.E) T, (lieCoords U X : U.E) = v := by
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := model U.E) hT
  let := d.chartedSpace
  let := d.lieGroup
  rw [subgroupLie_eq_range U T d] at hv
  obtain ⟨w, rfl⟩ := hv
  let F := (lieSubalgebraOfSubgroup (I := model U.E) T).toSubmodule
  let eT := leftInvariantDerivationLieEquivGroupLieAlgebra (I := model F) (G := T)
    (ContMDiffMul.isInteriorPoint (I := model F) (n := ∞) (by simp) (1 : T))
  refine ⟨d.lieMapSubtypeVal (eT.symm w), d.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup _, ?_⟩
  have h := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap d.subtypeVal (eT.symm w)
  have hfun : (⇑d.subtypeVal : T → U.G) = T.subtype := funext d.subtypeVal_apply
  rw [eT.apply_symm_apply, hfun] at h
  rw [d.lieMapSubtypeVal_apply]
  exact h

end Coordinates

theorem torusLie_abelian (u v : P.group.E) (hu : u ∈ torusLie P) (hv : v ∈ torusLie P) :
    groupBracket P.group u v = 0 := by
  have hc := FlagManifold.closedTorus P
  obtain ⟨X, hX, rfl⟩ := exists_lieCoords_of_mem_subgroupLie P.group _ hc u hu
  obtain ⟨Y, hY, rfl⟩ := exists_lieCoords_of_mem_subgroupLie P.group _ hc v hv
  let := (isotropyTorus_isTorus P).isMulCommutative
  have h := lie_eq_zero_of_mem_lieSubalgebraOfSubgroup (I := model P.group.E) hX hY
  have h2 := (lieCoords P.group).map_lie X Y
  rw [h, map_zero] at h2
  exact h2.symm

theorem adjoint_eq_conj (U : CompactLie) (g : U.G) (v : U.E) :
    adjointContinuousLinearMap (I := model U.E) g v =
      mfderiv (model U.E) (model U.E) (fun x => g * x * g⁻¹) 1 v :=
  (adjointContinuousLinearMap_apply g v).trans (DFunLike.congr_fun (mfderiv_congr
    (I := model U.E) (I' := model U.E)
    (funext (conjDiffeomorph_apply (I := model U.E) (n := 1) g))) v)

/-- The Lie algebra of the maximal isotropy torus is its own centralizer in 𝔨. -/
theorem torusLie_central (x : P.group.E) (hx : x ∈ sigmaEigenspace P 1)
    (hc : ∀ u ∈ torusLie P, groupBracket P.group u x = 0) : x ∈ torusLie P := by
  obtain ⟨y, rfl⟩ := (lieCoords P.group).surjective x
  obtain ⟨t, ht⟩ := exists_square_generator P
  have hF : WeylBlock.fixedGroup P t = isotropyTorus P := by
    ext g; exact (WeylBlock.mem_fixedGroup P t g).trans (twistedStabilizer_eq P t ht g)
  rw [torusLie, ← hF, WeylBlock.fixedGroup, fixedTangent_eq]
  apply sub_eq_zero.mpr
  have hT := (isotropyTorus_isTorus P).image_lieExp_lieSubalgebraOfSubgroup (I := model P.group.E)
  obtain ⟨Xt, hXt, hexp⟩ : (t : P.group.G) ∈ lieExp (I := model P.group.E) ''
      (lieSubalgebraOfSubgroup (I := model P.group.E) (isotropyTorus P) : Set _) := hT ▸ t.prop
  have hu := lieCoords_mem_subgroupLie P.group _ (FlagManifold.closedTorus P) Xt hXt
  have h0 : ⁅Xt, y⁆ = 0 := by
    apply (lieCoords P.group).injective
    exact ((lieCoords P.group).map_lie Xt y).trans ((hc _ hu).trans (map_zero (lieCoords P.group)).symm)
  have hAd := Ad_lieExp_apply_eq_self_of_lie_eq_zero (I := model P.group.E) h0
  rw [hexp, Ad_apply] at hAd
  have hAd' : adjointContinuousLinearMap (I := model P.group.E) (t : P.group.G)
      (lieCoords P.group y) = lieCoords P.group y :=
    ((tangentAd_apply (I := model P.group.E) (t : P.group.G) (lieCoords P.group y)).symm.trans
      ((LieEquiv.apply_symm_apply (lieCoords P.group) _).symm)).trans (congrArg (lieCoords P.group) hAd)
  let c (g : P.group.G) := (t : P.group.G) * g * (t : P.group.G)⁻¹
  have hcs : ContMDiff (model P.group.E) (model P.group.E) ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hd : mfderiv (model P.group.E) (model P.group.E) (WeylBlock.twist P t) 1 (lieCoords P.group y) =
      mfderiv (model P.group.E) (model P.group.E) c 1
        (mfderiv (model P.group.E) (model P.group.E) P.sigma 1 (lieCoords P.group y)) :=
    mfderiv_comp_apply_of_eq _ (hcs.mdifferentiable (by simp) _)
      (P.sigmaSmooth.mdifferentiable (by simp) _) (map_one P.sigma) _
  have hsx : mfderiv (model P.group.E) (model P.group.E) P.sigma 1 (lieCoords P.group y) = lieCoords P.group y :=
    (dsigma_apply P _).symm.trans ((mem_sigmaEigenspace_one P _).mp hx)
  change mfderiv (model P.group.E) (model P.group.E) (WeylBlock.twist P t) 1 (lieCoords P.group y) = lieCoords P.group y
  rw [hd, hsx]
  exact (adjoint_eq_conj P.group t _).symm.trans hAd'

end CartanDetection
