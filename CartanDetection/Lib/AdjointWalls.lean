module
public import TauCeti.Algebra.Lie.Weights.Projection
public import CartanDetection.Lib.CompactRootSpeed
public import CartanDetection.Lib.IntegrateOperators
public import Mathlib.Analysis.CStarAlgebra.Classes

/-! The adjoint action of an exponentiated real toral element on each ordinary
complex root space. Diagonalization identifies the walls by actual adjoint
stabilizers, not merely by a chosen arrangement of linear forms. -/
@[expose] public section
noncomputable section
namespace CartanDetection.ToralCartan
open Manifold TauCeti TauCeti.Lie LieAlgebra Module TensorProduct NormedSpace
open scoped Manifold ContDiff TensorProduct
variable (U : CompactLie)
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "L" => LeftInvariantDerivation (model U.E) U.G
local notation "LC" => ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G)

abbrev complexAd (g : U.G) := (Ad (I := model U.E) g).toLinearMap.baseChange ℂ

theorem ad_baseChange (x : L) (z : LC) : (ad ℝ L x).baseChange ℂ z = ⁅(1 : ℂ) ⊗ₜ[ℝ] x,z⁆ := by
  obtain ⟨a,b,rfl⟩ := exists_one_tmul_add_I_tmul z
  rw [lie_add (1 ⊗ₜ[ℝ] x : LC) (1 ⊗ₜ[ℝ] a : LC) (Complex.I ⊗ₜ[ℝ] b)]; simp

/-- Exponentiation of a real infinitesimal adjoint eigen-equation in the
complexification. This does not put a norm or topology on the tensor product. -/
theorem complexAd_eigenvector (x : L) (z : LC) (c : ℂ) (hz : ⁅(1 : ℂ) ⊗ₜ[ℝ] x,z⁆ = c • z) :
    complexAd U (lieExp x) z = Complex.exp c • z := by
  let : FiniteDimensional ℝ L := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have onePart (p : LC →ₗ[ℝ] L) (hp : ∀ w, p ((ad ℝ L x).baseChange ℂ w) = ⁅x,p w⁆) :
      p (Complex.exp c • z) = Ad (I := model U.E) (lieExp x) (p z) := by
    let F := (p.comp ((LinearMap.toSpanSingleton ℂ LC z).restrictScalars ℝ)).toContinuousLinearMap
    have h (t : ℂ) : F (ContinuousLinearMap.mul ℝ ℂ c t) = LinearMap.toContinuousLinearMap (ad ℝ L x) (F t) := by
      change p ((c*t) • z) = ⁅x,p (t • z)⁆
      rw [← hp, ((ad ℝ L x).baseChange ℂ).map_smul, ad_baseChange,hz,smul_smul,mul_comm]
    have he := ExponentialGraph.intertwine_exp _ _ F h 1
    rw [exp_mulLeft_apply,mul_one,← Complex.exp_eq_exp_ℂ] at he
    change p (Complex.exp c • z) = _ at he
    simpa only [F, LinearMap.coe_toContinuousLinearMap',LinearMap.comp_apply,LinearMap.restrictScalars_apply,LinearMap.toSpanSingleton_apply_one,x.Ad_lieExp_apply] using he
  apply complexification_ext
  · simpa [complexAd] using (onePart (realPart L) (fun _ => by simp)).symm
  · simpa [complexAd] using (onePart (imaginaryPart L) (fun _ => by simp)).symm

variable [FiniteDimensional ℝ (LeftInvariantDerivation (model U.E) U.G)]
    [IsKilling ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G))]
    (H : LieSubalgebra ℝ (LeftInvariantDerivation (model U.E) U.G)) [H.IsCartanSubalgebra] [IsLieAbelian H]
local notation "W" => LieModule.Weight ℂ (complexSub H) LC

theorem complexAd_weight (x : H) (χ : W) {z : LC} (hz : z ∈ LieAlgebra.rootSpace (complexSub H) χ) :
    complexAd U (lieExp x.val) z = Complex.exp (χ (torusReal H x)) • z :=
  complexAd_eigenvector U _ _ _ (IsKilling.lie_eq_smul_of_mem_rootSpace hz (torusReal H x))

/-- Componentwise evaluation of an operator diagonal in the ordinary weight
spaces, including the zero weight. -/
theorem project_diagonal (f : LC →ₗ[ℂ] LC) (a : W → ℂ)
    (hf : ∀ (χ : W) z, z ∈ rootSpace (complexSub H) χ → f z = a χ • z) (χ : W) (z : LC) :
    genWeightSpaceProjection ℂ (complexSub H) LC χ (f z) =
      a χ • genWeightSpaceProjection ℂ (complexSub H) LC χ z := by
  classical
  conv_lhs => rw [← sum_genWeightSpaceProjection_apply (K := ℂ) («L» := complexSub H) z,map_sum,map_sum]
  refine Finset.sum_eq_single χ (fun j _ hj => ?_) (by simp) |>.trans ?_
  · rw [hf _ _ (genWeightSpaceProjection_apply_mem j z),map_smul,genWeightSpaceProjection_apply_apply_of_ne hj,smul_zero]
  · rw [hf _ _ (genWeightSpaceProjection_apply_mem χ z),map_smul,genWeightSpaceProjection_apply_apply]

theorem diagonal_fixed_iff (f : LC →ₗ[ℂ] LC) (a : W → ℂ)
    (hf : ∀ (χ : W) z, z ∈ rootSpace (complexSub H) χ → f z = a χ • z) (z : LC) :
    f z = z ↔ ∀ χ, genWeightSpaceProjection ℂ (complexSub H) LC χ z ≠ 0 → a χ = 1 := by
  classical
  constructor
  · intro h χ hn
    have he := project_diagonal U H f a hf χ z
    rw [h] at he
    exact (smul_left_injective ℂ hn) (he.symm.trans (one_smul ℂ _).symm)
  · intro h
    conv_lhs => rw [← sum_genWeightSpaceProjection_apply (K := ℂ) («L» := complexSub H) z,map_sum]
    conv_rhs => rw [← sum_genWeightSpaceProjection_apply (K := ℂ) («L» := complexSub H) z]
    apply Finset.sum_congr rfl; intro χ _
    rw [hf _ _ (genWeightSpaceProjection_apply_mem _ _)]
    by_cases hn : genWeightSpaceProjection ℂ (complexSub H) LC χ z = 0
    · rw [hn,smul_zero]
    · rw [h χ hn,one_smul]

/-- The adjoint centralizer is constant on each stratum of the affine root
arrangement: only which roots give integral turns matters, not their values. -/
theorem fixed_exp_iff (x : H) (z : L) : Ad (I := model U.E) (lieExp x.val) z = z ↔
    ∀ χ : W, genWeightSpaceProjection ℂ (complexSub H) LC χ (1 ⊗ₜ[ℝ] z) ≠ 0 →
      ∃ k : ℤ, χ (torusReal H x) = k * (2 * Real.pi * Complex.I) := by
  have he := diagonal_fixed_iff U H (complexAd U (lieExp x.val)) _ (fun χ _ hz => complexAd_weight U H x χ hz) (1 ⊗ₜ[ℝ] z)
  simp only [Complex.exp_eq_one_iff] at he
  rw [← he]
  change _ ↔ (Ad (I := model U.E) (lieExp x.val)).toLinearMap.baseChange ℂ _ = _
  rw [LinearMap.baseChange_tmul]
  exact ⟨fun h => congrArg (fun v : L => (1 : ℂ) ⊗ₜ[ℝ] v) h,fun h => by simpa using congrArg (realPart L) h⟩

end CartanDetection.ToralCartan
