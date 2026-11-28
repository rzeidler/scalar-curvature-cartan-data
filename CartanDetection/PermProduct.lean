module
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-! Products of linear combinations of square-zero elements.

For commuting elements `x l` with `x l * x l = 0`, the product over `a` of the linear combinations
`∑ l, c a l * x l` equals the permanent of the coefficient matrix times `∏ l, x l`. -/
@[expose] public section
namespace CartanDetection

open Finset Matrix

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

/-- A product of square-zero elements along a non-injective index map vanishes. -/
theorem prod_comp_eq_zero_of_not_injective (x : ι → R) (hx : ∀ l, x l * x l = 0) (f : ι → ι)
    (hf : ¬ Function.Injective f) : ∏ a, x (f a) = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    simpa [Function.Injective] using hf
  rw [← Finset.mul_prod_erase univ (fun a => x (f a)) (mem_univ a),
    ← Finset.mul_prod_erase (univ.erase a) (fun a => x (f a))
      (Finset.mem_erase.mpr ⟨hne.symm, mem_univ b⟩),
    ← mul_assoc, hab, hx, zero_mul]

/-- The permanent commutes with ring homomorphisms. -/
theorem map_permanent (φ : S →+* R) (c : Matrix ι ι S) :
    φ c.permanent = (c.map φ).permanent := by
  simp [Matrix.permanent, map_sum, map_prod]

/-- The product of linear combinations of square-zero elements is the permanent of the coefficient
matrix times the product of the elements. -/
theorem prod_sum_mul_eq_permanent (x : ι → R) (hx : ∀ l, x l * x l = 0) (c : Matrix ι ι R) :
    ∏ a, ∑ l, c a l * x l = c.permanent * ∏ l, x l := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← Matrix.permanent_transpose,
    Matrix.permanent, Finset.sum_mul]
  simp only [Finset.prod_mul_distrib, Matrix.transpose_apply]
  have key : ∑ σ : Equiv.Perm ι, (∏ i, c i (σ i)) * ∏ l, x l =
      ∑ f ∈ (univ : Finset (Equiv.Perm ι)).map
          (⟨fun σ : Equiv.Perm ι => (σ : ι → ι), DFunLike.coe_injective⟩ : Equiv.Perm ι ↪ (ι → ι)),
        (∏ a, c a (f a)) * ∏ a, x (f a) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    rw [Equiv.prod_comp σ x]
  rw [key]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
  rw [prod_comp_eq_zero_of_not_injective x hx f, mul_zero]
  intro hinj
  refine hf (Finset.mem_map.mpr
    ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), mem_univ _, rfl⟩)

/-- Version of `prod_sum_mul_eq_permanent` with coefficients transported along a ring
homomorphism. -/
theorem prod_sum_map_mul_eq_permanent (φ : S →+* R) (x : ι → R) (hx : ∀ l, x l * x l = 0)
    (c : Matrix ι ι S) :
    ∏ a, ∑ l, φ (c a l) * x l = φ c.permanent * ∏ l, x l := by
  rw [map_permanent]
  exact prod_sum_mul_eq_permanent x hx (c.map φ)

end CartanDetection
