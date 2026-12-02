module
public import CartanDetection.Lib.ToralCartan

/-! An ordinary complex root restricted to the real Lie algebra of a maximal
torus has purely imaginary values. The real covector measuring its rotation
speed is its imaginary part. Dividing that speed by 2π measures full turns. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie LieAlgebra TensorProduct
open scoped Manifold ContDiff TensorProduct
namespace CartanDetection.ToralCartan
variable {L : Type} [LieRing L] [LieAlgebra ℝ L]

/-- A nonzero eigenvector for the complexification of a real skew operator
cannot expand or contract. The two components give the same assertion without
choosing orthonormal coordinates on the complexification. -/
theorem imaginary_ad_eigenvalue (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant L) (x : L) {z : ℂ ⊗[ℝ] L}
    (hz : z ≠ 0) (c : ℂ) (he : ⁅(1 : ℂ) ⊗ₜ[ℝ] x,z⁆ = c • z) : c.re = 0 := by
  obtain ⟨v,w,rfl⟩ := exists_one_tmul_add_I_tmul z
  rw [lie_add (1 ⊗ₜ[ℝ] x : ℂ ⊗[ℝ] L) (1 ⊗ₜ[ℝ] v : ℂ ⊗[ℝ] L) (Complex.I ⊗ₜ[ℝ] w),smul_one_tmul_add_I_tmul] at he
  simp only [LieAlgebra.ExtendScalars.bracket_tmul,one_mul,one_tmul_add_I_tmul_inj] at he
  have hv := hi x v v
  have hw := hi x w w
  rw [hs.eq v ⁅x,v⁆,he.1] at hv
  rw [hs.eq w ⁅x,w⁆,he.2] at hw
  simp only [map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hs.eq w v] at hv hw
  have nonneg (a : L) : 0 ≤ B a a := by by_cases h : a = 0; simp [h]; exact (hp a h).le
  have hsum : 0 < B v v + B w w := by
    by_cases h : v = 0
    · have hn : w ≠ 0 := fun hw => hz (by simp [h,hw])
      exact add_pos_of_nonneg_of_pos (nonneg _) (hp _ hn)
    · exact add_pos_of_pos_of_nonneg (hp _ h) (nonneg _)
  exact (mul_eq_zero.mp (show c.re * (B v v + B w w) = 0 by linarith only [hv,hw])).resolve_right hsum.ne'

variable (H : LieSubalgebra ℝ L)
/-- Inclusion of the compact real form of the toral subalgebra. -/
def torusReal : H →ₗ[ℝ] complexSub H :=
  ((TensorProduct.mk ℝ ℂ L 1).comp H.subtype).codRestrict ((complexSub H).toSubmodule.restrictScalars ℝ) fun x =>
    (mem_complexSub H _).mpr (by simp)

@[simp] theorem torusReal_coe (x : H) : (torusReal H x).val = (1 : ℂ) ⊗ₜ[ℝ] x.val := rfl

variable [IsLieAbelian H] [H.IsCartanSubalgebra] [FiniteDimensional ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]

theorem root_realPart_zero (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant L) (i : (complexSub H).root) (x : H) :
    ((IsKilling.rootSystem (complexSub H)).root i (torusReal H x)).re = 0 := by
  obtain ⟨z,hz,hn⟩ := i.val.exists_ne_zero
  exact imaginary_ad_eigenvalue B hs hp hi x.val hn _ (IsKilling.lie_eq_smul_of_mem_rootSpace hz (torusReal H x))

/-- Real adjoint frequencies in turns (rather than radians) per unit of toral
Lie algebra. The inverse coroot scaling is needed for the period lattice. -/
def frequency (i : (complexSub H).root) : Module.Dual ℝ H :=
  (2 * Real.pi)⁻¹ • Complex.imLm.comp ((((IsKilling.rootSystem (complexSub H)).root i).restrictScalars ℝ).comp (torusReal H))

end CartanDetection.ToralCartan
