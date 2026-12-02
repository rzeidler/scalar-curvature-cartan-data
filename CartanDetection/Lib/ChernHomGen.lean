module
public import CartanDetection.Lib.ChernHom

/-! The Chern character homomorphism for an additive family of scalar two-forms on an arbitrary
manifold: if `F : D →+ Ω²(M; ℂ)` is additive then `μ ↦ exp(i/2π · F μ)` is multiplicative and
extends to an algebra homomorphism from the group algebra of `D` to the centre of the form
ring. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
variable {D : Type*} [AddCommGroup D]

attribute [local instance] ratModule

section
variable (F : D →+ FormAlg I M ℂ) (hF : ∀ μ, IsHom 2 (F μ)) (N : ℕ)
  (hN : finrank ℝ E < N * 2)

/-- `exp(i/2π · F μ)`, truncated at `N`. -/
def gCh (μ : D) : FormAlg I M ℂ :=
  ∑ k ∈ Finset.range N, constElt I M (cplxEnd (evenCoefficient k)) * F μ ^ k

include hF in
theorem gF_mem_center (μ : D) : F μ ∈ Subring.center (FormAlg I M ℂ) :=
  IsHom.mem_center (m := 1) (hF μ)

include hF in
theorem gZ_mem_center (μ : D) :
    cst I M chernScale * F μ ∈ Subring.center (FormAlg I M ℂ) :=
  Subring.mul_mem _ (cst_mem_center _) (gF_mem_center F hF μ)

include hF in
theorem gZ_pow (μ : D) (k : ℕ) :
    (cst I M chernScale * F μ) ^ k = cst I M (chernScale ^ k) * F μ ^ k := by
  have hc : Commute (cst I M chernScale) (F μ) :=
    (Subring.mem_center_iff.mp (cst_mem_center _) _).symm
  rw [hc.mul_pow, map_pow]

include hF hN in
theorem gZ_pow_eq_zero (μ : D) : (cst I M chernScale * F μ) ^ N = 0 := by
  rw [gZ_pow F hF, ((hF μ).pow N).eq_zero hN, mul_zero]

include hF hN in
theorem gCh_eq_exp (μ : D) : gCh F N μ = IsNilpotent.exp (cst I M chernScale * F μ) := by
  rw [exp_eq_cst_sum (gZ_pow_eq_zero F hF N hN μ), gCh]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gZ_pow F hF, ← mul_assoc, ← map_mul, ← cst_apply]
  congr 2
  rw [evenCoefficient, mul_comm]

include hF hN in
theorem gCh_add (μ ν : D) : gCh F N (μ + ν) = gCh F N μ * gCh F N ν :=
  (gCh_eq_exp F hF N hN (μ + ν)).trans
    ((congrArg IsNilpotent.exp ((congrArg (fun a => cst I M chernScale * a)
        (map_add F μ ν)).trans (mul_add _ _ _))).trans
      ((exp_add_of_center (gZ_mem_center F hF ν) (gZ_pow_eq_zero F hF N hN μ)
        (gZ_pow_eq_zero F hF N hN ν)).trans
        (congrArg₂ (fun a b => a * b) (gCh_eq_exp F hF N hN μ).symm
          (gCh_eq_exp F hF N hN ν).symm)))

include hF hN in
theorem gCh_zero : gCh F N 0 = 1 := by
  rw [gCh_eq_exp F hF N hN, map_zero, mul_zero]
  exact exp_zero'

include hF in
theorem gCh_mem_center (μ : D) : gCh F N μ ∈ Subring.center (FormAlg I M ℂ) := by
  rw [gCh]
  exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (constElt_mem_center _)
    (Subring.pow_mem _ (gF_mem_center F hF μ) k)

end

variable (I M) in
/-- Constants as a homomorphism to the centre. -/
def cstCen : ℂ →+* Subring.center (FormAlg I M ℂ) :=
  (cst I M).codRestrict (Subring.center (FormAlg I M ℂ)) fun c => cst_mem_center c

variable (I M) in
/-- The centre of the scalar form ring as a complex algebra. -/
@[reducible] def cenAlgebra : Algebra ℂ (Subring.center (FormAlg I M ℂ)) := (cstCen I M).toAlgebra

attribute [local instance] cenAlgebra

variable (F : D →+ FormAlg I M ℂ) (hF : ∀ μ, IsHom 2 (F μ)) (N : ℕ)
  (hN : finrank ℝ E < N * 2)

/-- `μ ↦ exp(i/2π · F μ)` as a monoid homomorphism. -/
def gChMonoidHom : Multiplicative D →* Subring.center (FormAlg I M ℂ) where
  toFun μ := ⟨gCh F N μ.toAdd, gCh_mem_center F hF N _⟩
  map_one' := Subtype.ext (gCh_zero F hF N hN)
  map_mul' μ ν := Subtype.ext (gCh_add F hF N hN μ.toAdd ν.toAdd)

/-- The Chern character on the group algebra of `D`. -/
def gChHom : AddMonoidAlgebra ℂ D →ₐ[ℂ] Subring.center (FormAlg I M ℂ) :=
  AddMonoidAlgebra.lift ℂ (Subring.center (FormAlg I M ℂ)) D (gChMonoidHom F hF N hN)

theorem gChHom_single (μ : D) (c : ℂ) :
    ((gChHom F hF N hN (AddMonoidAlgebra.single μ c) : Subring.center (FormAlg I M ℂ)) :
      FormAlg I M ℂ) = cst I M c * gCh F N μ := by
  rw [gChHom, AddMonoidAlgebra.lift_single]
  rfl

end CartanDetection
