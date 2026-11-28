module
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-! Positivity of the permanent of a real Gram matrix of nonzero vectors.

Writing the Gram matrix in coordinates `c i a` with respect to an orthonormal basis, the permanent
is `(1 / n!) ∑_f (S f)²` where `S f = ∑_σ ∏_i c (σ i) (f i)` are (up to multiplicity) the
coefficients of the product of the linear forms `⟨v i, ·⟩`; this product is not identically zero
since a real vector space is not a finite union of hyperplanes. -/
@[expose] public section
namespace CartanDetection

open Finset Matrix

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The symmetrised coefficient `S f = ∑_σ ∏_i c (σ i) (f i)`. -/
def symCoeff (c : ι → α → ℝ) (f : ι → α) : ℝ :=
  ∑ σ : Equiv.Perm ι, ∏ i, c (σ i) (f i)

theorem sum_prod_perm_eq_permanent (G : Matrix ι ι ℝ) (τ : Equiv.Perm ι) :
    ∑ σ : Equiv.Perm ι, ∏ i, G (σ i) (τ i) = G.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
  rw [← Equiv.prod_comp τ (fun j => G ((Equiv.mulRight τ⁻¹ σ) j) j)]
  simp

theorem sum_sq_symCoeff (c : ι → α → ℝ) :
    ∑ f : ι → α, symCoeff c f ^ 2 =
      (Fintype.card ι).factorial *
        (Matrix.of fun i j => ∑ a, c i a * c j a).permanent := by
  have h1 : ∀ f : ι → α, symCoeff c f ^ 2 =
      ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ∏ i, c (σ i) (f i) * c (τ i) (f i) := by
    intro f
    rw [sq, symCoeff, Finset.sum_mul_sum]
    simp_rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ σ : Equiv.Perm ι, ∑ f : ι → α, ∑ τ : Equiv.Perm ι,
      ∏ i, c (σ i) (f i) * c (τ i) (f i) =
      ∑ τ : Equiv.Perm ι, ∏ i, (Matrix.of fun i j => ∑ a, c i a * c j a) (σ i) (τ i) := by
    intro σ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.of_apply]
    rw [Finset.prod_univ_sum]
    simp
  simp_rw [h2]
  rw [Finset.sum_comm]
  simp_rw [sum_prod_perm_eq_permanent]
  simp [Fintype.card_perm]

theorem sum_symCoeff_mul_prod (c : ι → α → ℝ) (x : α → ℝ) :
    ∑ f : ι → α, symCoeff c f * ∏ i, x (f i) =
      (Fintype.card ι).factorial * ∏ i, ∑ a, c i a * x a := by
  simp_rw [symCoeff, Finset.sum_mul, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  have h2 : ∀ σ : Equiv.Perm ι, ∑ f : ι → α, ∏ i, c (σ i) (f i) * x (f i) =
      ∏ i, ∑ a, c i a * x a := by
    intro σ
    rw [← Equiv.prod_comp σ (fun i => ∑ a, c i a * x a), Finset.prod_univ_sum]
    simp
  simp_rw [h2]
  simp [Fintype.card_perm]

/-- Coordinate form: if `G i j = ∑ a, c i a * c j a` and some `x` is annihilated by none of the
linear forms `x ↦ ∑ a, c i a * x a`, then the permanent of `G` is positive. -/
theorem permanent_pos_of_coords (c : ι → α → ℝ) (x : α → ℝ)
    (hx : ∀ i, ∑ a, c i a * x a ≠ 0) :
    0 < (Matrix.of fun i j => ∑ a, c i a * c j a).permanent := by
  have hfact : (0 : ℝ) < (Fintype.card ι).factorial := by exact_mod_cast Nat.factorial_pos _
  have hsq := sum_sq_symCoeff c
  by_contra hneg
  rw [not_lt] at hneg
  have hle : ∑ f : ι → α, symCoeff c f ^ 2 ≤ 0 := by
    rw [hsq]; exact mul_nonpos_of_nonneg_of_nonpos hfact.le hneg
  have hzero : ∑ f : ι → α, symCoeff c f ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun f _ => sq_nonneg _)
  have hS : ∀ f : ι → α, symCoeff c f = 0 := by
    intro f
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => sq_nonneg (symCoeff c f))).1 hzero f
      (Finset.mem_univ f)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hprod := sum_symCoeff_mul_prod c x
  simp only [hS, zero_mul, Finset.sum_const_zero] at hprod
  have : ∏ i, ∑ a, c i a * x a ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx i
  exact (mul_ne_zero hfact.ne' this) hprod.symm

/-- The permanent of a real Gram matrix of nonzero vectors is positive. -/
theorem permanent_gram_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (v : ι → V) (hv : ∀ i, v i ≠ 0) :
    0 < (Matrix.of fun i j => (inner ℝ (v i) (v j) : ℝ)).permanent := by
  let b := stdOrthonormalBasis ℝ V
  obtain ⟨y, hy⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => (innerSL ℝ (v i)).toLinearMap) (fun i => ⟨v i, by simpa using hv i⟩)
  have h := permanent_pos_of_coords (fun i a => inner ℝ (v i) (b a)) (fun a => inner ℝ (b a) y)
    (fun i => by
      rw [b.sum_inner_mul_inner]
      simpa using hy i)
  have hG : (Matrix.of fun i j => (inner ℝ (v i) (v j) : ℝ)) =
      Matrix.of fun i j => ∑ a, inner ℝ (v i) (b a) * inner ℝ (v j) (b a) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [← b.sum_inner_mul_inner (v i) (v j)]
    exact Finset.sum_congr rfl fun a _ => by rw [real_inner_comm (v j) (b a)]
  rw [hG]
  exact h

/-- Bilinear form version: the permanent of the Gram matrix of nonzero vectors with respect to a
symmetric positive definite bilinear form is positive. -/
theorem permanent_bilin_gram_pos {T : Type*} [AddCommGroup T] [Module ℝ T]
    [FiniteDimensional ℝ T] (B : LinearMap.BilinForm ℝ T)
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (h : ι → T) (hh : ∀ i, h i ≠ 0) :
    0 < (Matrix.of fun i j => B (h i) (h j)).permanent := by
  let cd : InnerProductSpace.Core ℝ T :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => by simpa using hsymm y x
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · simp [hx]
        · simpa using (hpos x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra hne
        exact (hpos x hne).ne' hx }
  let _ : NormedAddCommGroup T := cd.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ T := InnerProductSpace.ofCore cd.toCore
  exact permanent_gram_pos h hh

end CartanDetection
