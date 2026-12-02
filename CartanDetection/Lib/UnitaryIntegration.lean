module
public import TauCeti.RepresentationTheory.Compact.UnitaryModel
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import CartanDetection.Datum
public import CartanDetection.Lib.RadialNeighborhood
public import CartanDetection.Lib.IrreduciblePeriods
public import TauCeti.Analysis.Matrix.EuclideanLin
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Integrate finite-dimensional irreducible complexified Lie algebra modules
as smooth unitary representations, retaining an explicit linear equivalence
that intertwines the prescribed infinitesimal action. -/
@[expose] public section
noncomputable section
namespace CartanDetection.UnitaryIntegration
open Manifold TauCeti TauCeti.Lie NormedSpace TensorProduct Module IrreduciblePeriods
open scoped ContDiff Manifold TensorProduct Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
variable (U : CompactLie)

private theorem action_smooth {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : _root_.ContRepresentation ℂ U.G V) (hc : Continuous π) : ContMDiff (model U.E) (model (V →L[ℂ] V)) ∞ π := by
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  letI : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ..
  let A := V →L[ℂ] V
  let r : U.G →* A := π
  have hu : Continuous r.toHomUnits := Units.isOpenEmbedding_val.continuous_iff.mpr hc
  exact Units.contMDiff_val.comp (contMDiff_of_continuous_monoidHom (I := model U.E) (I' := model A) r.toHomUnits hu)

local notation "L" => LeftInvariantDerivation (model U.E) U.G
abbrev velocity := Helgason.tangentCoords U
abbrev differential (ρ : UnitaryRep U) (x : L) : ρ.toHermitianSpace.Op := mfderiv (model U.E) (model ρ.toHermitianSpace.Op) ρ.act 1 (velocity U x)

variable [SimplyConnectedSpace U.G] (M : Type) [AddCommGroup M] [Module ℂ M]
  [LieRingModule (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G)) M]
  [LieModule ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G)) M]
  [LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G)) M] [FiniteDimensional ℂ M]

/-- Coordinates on the integrated carrier identify the actual manifold
differential with the real-form action on the original module. -/
theorem realize : ∃ (ρ : UnitaryRep U) (e : M ≃ₗ[ℂ] ρ.V), ∀ (x : L) v,
    differential U ρ x (e v) = e ⁅(1:ℂ) ⊗ₜ[ℝ] x,v⁆ := by
  let b := finBasis ℂ M
  let n := Fin (finrank ℂ M)
  let V := EuclideanSpace ℂ n
  let a := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  let j : M ≃ₗ[ℂ] V := b.equivFun.trans (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm
  obtain ⟨r,hr,he⟩ := integrate_irreducible b U
  let π : _root_.ContRepresentation ℂ U.G V := .ofMonoidHom (a.toAlgEquiv.toAlgHom.toMonoidHom.comp ((Units.coeHom _).comp r))
  have hc : Continuous π := Matrix.continuous_toEuclideanCLM.comp (Units.continuous_val.comp hr)
  obtain ⟨u,hu⟩ := _root_.ContRepresentation.exists_isUnitary_congr π hc
  let τ := ContinuousLinearEquiv.congr u π
  let ρ : UnitaryRep U := { V := V, act := τ, unitary := hu.inner_map_map, smooth := action_smooth U τ (ContinuousLinearEquiv.continuous_congr u hc) }
  refine ⟨ρ,j.trans u.toLinearEquiv,fun x v => ?_⟩
  let X := a (realAction b x)
  let h (t : ℝ) := mulInvariantExp (I := model U.E) (G := U.G) (t • velocity U x)
  have exp_h (t : ℝ) : h t = lieExp (t • x) := by
    rw [lieExp_eq_mulInvariantExp]; change _ = mulInvariantExp (I := model U.E) (leftInvariantDerivationEquivGroupLieAlgebra _ _)
    rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_apply,map_smul]; rfl
  have hexp (t : ℝ) : π (h t) = exp (t • X) := by
    change a ((r (h t)).val) = _; rw [exp_h,he,expUnit_coe,NormedSpace.map_exp a Matrix.continuous_toEuclideanCLM]
    congr 1; rw [map_smul]; exact a.toAlgEquiv.toLinearMap.map_smul_of_tower t _
  have hpath : (fun t => τ (h t) (u (j v))) = fun t => u (exp (t • X) (j v)) := by
    funext t; change ContinuousLinearEquiv.congr u π (h t) _ = _; rw [ContinuousLinearEquiv.congr_apply,u.symm_apply_apply,hexp]
  have hu' := ρ.smooth.mdifferentiable (by simp) 1 |>.hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero (velocity U x)
  let ev (w : V) := ((ContinuousLinearMap.apply ℂ V w : (V →L[ℂ] V) →L[ℂ] V).restrictScalars ℝ)
  have h₁' : HasDerivAt (fun t => τ (h t) (u (j v))) (differential U ρ x (u (j v))) 0 := (ev _).hasFDerivAt.comp_hasDerivAt 0 hu'
  have h₂ : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by simpa using hasDerivAt_exp_smul_const X (0:ℝ)
  rw [hpath] at h₁'
  have h₃ : HasDerivAt (fun t : ℝ => u (exp (t • X) (j v))) (u (X (j v))) 0 :=
    (u.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((ev _).hasFDerivAt.comp_hasDerivAt 0 h₂)
  refine h₁'.unique h₃ |>.trans (congrArg u ?_)
  change a (realAction b x) (WithLp.toLp 2 (fun i => b.repr v i)) = _
  rw [Matrix.toEuclideanCLM_toLp]; apply congrArg (WithLp.toLp 2)
  exact LinearMap.toMatrix_mulVec_repr b b (LieModule.toEnd ℂ _ M ((1:ℂ) ⊗ₜ[ℝ] x)) v

end CartanDetection.UnitaryIntegration
