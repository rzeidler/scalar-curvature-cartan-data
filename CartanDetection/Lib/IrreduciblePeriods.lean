module
public import CartanDetection.Lib.IntegrateOperators
public import TauCeti.Algebra.Lie.Weights.Central
public import TauCeti.Algebra.Lie.Killing.Perfect
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.Exponential.Log
public import CartanDetection.Lib.CompactSemisimple
public import CartanDetection.GeometryBase
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import TauCeti.Algebra.Lie.Killing.BaseChange
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Integrate a finite-dimensional irreducible module of the complexified Lie
algebra of a simply connected compact group. In the determinant-one group the
commutant consists of scalar roots of unity by Schur. No circle-integrality
condition is imposed on the input module. -/
@[expose] public section
noncomputable section
namespace CartanDetection.IrreduciblePeriods
open Manifold TauCeti TauCeti.Lie LieAlgebra Module TensorProduct NormedSpace
open scoped Manifold ContDiff TensorProduct Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal
variable {L : Type} [LieRing L] [LieAlgebra ℝ L]
local notation "LC" => ℂ ⊗[ℝ] L
variable {M : Type} [AddCommGroup M] [Module ℂ M] [LieRingModule (ℂ ⊗[ℝ] L) M] [LieModule ℂ (ℂ ⊗[ℝ] L) M]
variable {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℂ M)
local notation "Mat" => Matrix n n ℂ
local notation "e" => LinearMap.toMatrixAlgEquiv b

def matrixAction := (e).toAlgHom.toLieHom.comp (LieModule.toEnd ℂ (ℂ ⊗[ℝ] L) M)

def realAction : L →ₗ⁅ℝ⁆ Mat where
  __ := ((matrixAction (L := L) b).toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ L 1)
  map_lie' {x y} := by simpa using (matrixAction (L := L) b).map_lie ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)

variable [LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] L) M]

theorem commutant_scalar (u : Mat) (h : ∀ x, Commute u (realAction (L := L) b x)) :
    ∃ c : ℂ, u = c • 1 := by
  have : FiniteDimensional ℂ M := b.finiteDimensional_of_finite
  let F := (e).symm u
  have hc (z : LC) : Commute u (matrixAction b z) := by
    obtain ⟨v,w,rfl⟩ := exists_one_tmul_add_I_tmul z
    rw [map_add,show Complex.I ⊗ₜ[ℝ] w = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] w) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul]
    exact (h v).add_right ((h w).smul_right _)
  let f : M →ₗ⁅ℂ,LC⁆ M := { F with
    map_lie' := fun {z m} => by
      have he := congrArg (e).symm (hc z).eq
      simp only [map_mul] at he
      change (e).symm u * (e).symm ((e) (LieModule.toEnd ℂ LC M z)) = _ at he
      simp only [AlgEquiv.symm_apply_apply] at he
      change F * LieModule.toEnd ℂ LC M z = (e).symm ((e) (LieModule.toEnd ℂ LC M z)) * F at he
      rw [AlgEquiv.symm_apply_apply] at he
      exact LinearMap.congr_fun he m }
  obtain ⟨c,hc⟩ := exists_forall_apply_eq_smul ℂ LC M f
  refine ⟨c,(e).symm.injective ?_⟩
  ext m; simpa [f,F] using hc m

abbrev detOne (n : Type) [Fintype n] [DecidableEq n] :=
  (Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ)).ker

include b in
theorem finite_commutant : {u : Matˣ | u ∈ detOne n ∧ ∀ x, Commute (u : Mat) (realAction (L := L) b x)}.Finite := by
  classical
  letI : FiniteDimensional ℂ M := b.finiteDimensional_of_finite
  letI : Nontrivial M := LieModule.nontrivial_of_isIrreducible ℂ LC M
  have hn : 0 < Fintype.card n := by rw [← Module.finrank_eq_card_basis b]; exact Module.finrank_pos
  let A := ((Polynomial.nthRoots (Fintype.card n) (1 : ℂ)).toFinset : Set ℂ)
  apply Set.Finite.of_finite_image (f := (Units.val : Matˣ → Mat)) _ Units.val_injective.injOn
  apply ((Set.toFinite A).image (fun c : ℂ => c • (1 : Mat))).subset
  rintro _ ⟨u,⟨hd,hu⟩,rfl⟩
  obtain ⟨c,hc⟩ := commutant_scalar b u.val hu
  have hdet : (u : Mat).det = 1 := congrArg Units.val hd
  refine ⟨c,?_,hc.symm⟩
  simpa [A, Polynomial.mem_nthRoots hn, hc, Matrix.det_smul] using hdet

variable (U : CompactLie) [SimplyConnectedSpace U.G]
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "𝔲" => LeftInvariantDerivation (model U.E) U.G

/-- A group representation whose value on every exponential is the exponential
of the given infinitesimal representation in the specified basis. -/
theorem integrate_irreducible [LieRingModule (ℂ ⊗[ℝ] 𝔲) M] [LieModule ℂ (ℂ ⊗[ℝ] 𝔲) M]
    [LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] 𝔲) M] : ∃ ρ : U.G →* Matˣ, Continuous ρ ∧
    ∀ x : 𝔲, ρ (lieExp x) = expUnit (realAction b x) := by
  let : FiniteDimensional ℝ 𝔲 := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let : IsKilling ℂ (ℂ ⊗[ℝ] 𝔲) := (isKilling_baseChange_iff ℝ ℂ 𝔲).mpr U.isKilling
  let : FiniteDimensional ℂ M := b.finiteDimensional_of_finite
  apply ExponentialGraph.integrate_operator U _ (detOne n) _ (finite_commutant b)
  intro x; apply Units.ext
  change (expUnit (realAction b x) : Mat).det = 1
  rw [expUnit_coe, Matrix.det_exp]
  suffices h : (realAction b x).trace = 0 by rw [h,exp_zero]
  change (LinearMap.toMatrix b b (LieModule.toEnd ℂ _ M ((1 : ℂ) ⊗ₜ[ℝ] x))).trace = 0
  rw [← LinearMap.trace_eq_matrix_trace ℂ b]
  apply LieModule.trace_toEnd_eq_zero_of_mem_lcs ℂ (ℂ ⊗[ℝ] 𝔲) M le_rfl
  apply LieModule.derivedSeries_le_lowerCentralSeries ℂ _ 1
  rw [derivedSeries_one_eq_top_of_isKilling]; exact LieSubmodule.mem_top _

end CartanDetection.IrreduciblePeriods
