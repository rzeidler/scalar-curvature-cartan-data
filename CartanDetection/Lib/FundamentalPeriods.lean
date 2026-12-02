module
public import CartanDetection.Lib.IrreduciblePeriods
public import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
public import TauCeti.Analysis.Normed.Operator.Exponential
public import TauCeti.Analysis.Matrix.EuclideanLin
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import CartanDetection.GeometryBase
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Pairing an exponential period with a fundamental highest weight gives an
integer number of turns. Use the irreducible quotient of the Verma module and
integrate it on the actual group; no assertion about the exponential lattice
is needed to construct that representation. -/
@[expose] public section
noncomputable section
namespace CartanDetection.IrreduciblePeriods
open Manifold TauCeti TauCeti.Lie Module LieAlgebra NormedSpace TensorProduct
open scoped Manifold ContDiff TensorProduct Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

/-- One eigenvalue of an operator of period one is an integral multiple of 2πi. -/
theorem matrix_eigen_period {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : exp A = 1) {v : n → ℂ} (hv : v ≠ 0) (c : ℂ) (h : A.mulVec v = c • v) :
    ∃ k : ℤ, c = k * (2 * Real.pi * Complex.I) := by
  let a := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  let w := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun h => hv ((WithLp.toLp_injective 2) (h.trans (WithLp.toLp_zero 2).symm))
  have he : a A w = c • w := by rw [Matrix.toEuclideanCLM_toLp,h]; rfl
  have h1 : exp (a A) = 1 := by rw [← NormedSpace.map_exp _ Matrix.continuous_toEuclideanCLM,hA,map_one]
  have hh := (a A).exp_apply_of_apply_eq_smul he
  rw [h1,one_apply_eq_self] at hh
  apply Complex.exp_eq_one_iff.mp
  rw [Complex.exp_eq_exp_ℂ]
  exact (smul_left_injective ℂ hw) (hh.symm.trans (one_smul ℂ w).symm)

variable (U : CompactLie) [SimplyConnectedSpace U.G]
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "𝔲" => LeftInvariantDerivation (model U.E) U.G
local notation "LC" => ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G)

/-- Test an arbitrary infinitesimal eigenvalue in an irreducible module. -/
theorem period_eigenvalue {M : Type} [AddCommGroup M] [Module ℂ M] [LieRingModule LC M]
    [LieModule ℂ LC M] [LieModule.IsIrreducible ℂ LC M] [FiniteDimensional ℂ M]
    (x : 𝔲) (hx : lieExp x = 1) {v : M} (hv : v ≠ 0) (c : ℂ)
    (h : ⁅(1 : ℂ) ⊗ₜ[ℝ] x,v⁆ = c • v) : ∃ k : ℤ, c = k * (2 * Real.pi * Complex.I) := by
  let b := Module.finBasis ℂ M
  obtain ⟨ρ,_,he⟩ := integrate_irreducible b U
  have h1 := congrArg Units.val (he x).symm
  rw [hx,map_one,expUnit_coe] at h1
  apply matrix_eigen_period (realAction b x) h1 (v := (b.repr v : _ → ℂ)) _ c
  · change (LinearMap.toMatrix b b (LieModule.toEnd ℂ LC M ((1 : ℂ) ⊗ₜ[ℝ] x))).mulVec (b.repr v) = _
    rw [LinearMap.toMatrix_mulVec_repr]; simpa [LieModule.toEnd_apply_apply,h]
  · intro e; apply hv; apply b.repr.injective; ext i; simpa using congrFun e i

section Highest
variable [FiniteDimensional ℝ (LeftInvariantDerivation (model U.E) U.G)] [IsKilling ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G))]
variable (H : LieSubalgebra ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G))) [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base)

theorem dominant_period (lam : Dual ℂ H) (hd : IsDominantIntegral b lam) (x : 𝔲) (hx : lieExp x = 1)
    (y : H) (hy : (y : LC) = (1 : ℂ) ⊗ₜ[ℝ] x) : ∃ k : ℤ, lam y = k * (2 * Real.pi * Complex.I) := by
  let := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hd
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b lam
  exact period_eigenvalue U x hx hv.ne_zero _ (hy ▸ hv.lie_eq_smul y)

/-- Every simple-coroot coordinate of a period in the compact real form is
an integral multiple of 2πi. The dual basis vector is dominant integral, so
the test uses its fundamental representation. -/
theorem fundamental_period (i : b.support) (x : 𝔲) (hx : lieExp x = 1)
    (y : H) (hy : (y : LC) = (1 : ℂ) ⊗ₜ[ℝ] x) : ∃ k : ℤ, b.toCoweightBasis.repr y i = k * (2 * Real.pi * Complex.I) := by
  classical
  apply dominant_period U H b (b.toCoweightBasis.coord i) _ x hx y hy
  apply isDominantIntegral_iff.mpr
  intro j hj
  refine ⟨if i = ⟨j,hj⟩ then 1 else 0,?_⟩
  rw [← b.toCoweightBasis_apply ⟨j,hj⟩,Basis.coord_apply,Basis.repr_self]
  split_ifs with h <;> simp_all [Finsupp.single_apply,eq_comm]

end Highest
end CartanDetection.IrreduciblePeriods
