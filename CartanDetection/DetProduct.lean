module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Center
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

/-! The ordered product of `s` central linear combinations of `s` pairwise anticommuting
square-zero elements is the determinant of the coefficient matrix times the ordered product of
the elements. -/
@[expose] public section
namespace CartanDetection

/-- Left multiplication by a square-zero element `z` kills the central multiples of `z` in each
factor of a product whose remaining parts anticommute with `z`. -/
theorem mul_prod_add_central_mul {R : Type*} [Ring R] {ι : Type*} (z : R) (hz : z * z = 0)
    (y d : ι → R) (hd : ∀ a r, r * d a = d a * r) (hy : ∀ a, z * y a = -(y a * z))
    (L : List ι) :
    z * (L.map fun a => y a + d a * z).prod = z * (L.map y).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc, mul_add,
      ← mul_assoc z (d a), hd a z, mul_assoc (d a), hz, mul_zero, add_zero, hy, neg_mul,
      mul_assoc, ih, ← mul_assoc z, hy, neg_mul, mul_assoc]

/-- Moving the `l`-th factor of an ordered product of anticommuting elements to the front
costs the sign `(-1)^l`. -/
theorem mul_prod_succAbove {R : Type*} [Ring R] {s : ℕ} (x : Fin (s + 1) → R)
    (hx : ∀ i j, x i * x j = -(x j * x i)) (l : Fin (s + 1)) :
    x l * (List.ofFn fun m : Fin s => x (l.succAbove m)).prod =
      (-1) ^ (l : ℕ) * (List.ofFn x).prod := by
  induction s with
  | zero =>
    obtain rfl : l = 0 := Fin.fin_one_eq_zero l
    simp [List.ofFn_succ]
  | succ s ih =>
    induction l using Fin.cases with
    | zero => simp
    | succ l =>
      have h := ih (fun m => x m.succ) (fun i j => hx _ _) l
      rw [List.ofFn_succ, List.ofFn_succ (f := x), List.prod_cons, List.prod_cons]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.val_succ]
      rw [← mul_assoc, hx, neg_mul, mul_assoc, h]
      rcases neg_one_pow_eq_or R (l : ℕ) with h' | h' <;> simp [h', pow_succ]

/-- The ordered product of central linear combinations of pairwise anticommuting square-zero
elements is the determinant of the coefficients times the ordered product of the elements. -/
theorem prod_sum_mul_eq_det {R : Type*} [Ring R] {s : ℕ} (x : Fin s → R)
    (c : Matrix (Fin s) (Fin s) (Subring.center R))
    (hx : ∀ i j, x i * x j = -(x j * x i)) (hx2 : ∀ i, x i * x i = 0) :
    (List.ofFn fun a : Fin s => ∑ l, (c a l : R) * x l).prod =
      ((c.det : Subring.center R) : R) * (List.ofFn x).prod := by
  have hcen : ∀ (z : Subring.center R) (r : R), r * (z : R) = (z : R) * r :=
    fun z r => (Subring.mem_center_iff.mp z.2 r)
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ, List.prod_cons, Finset.sum_mul, Matrix.det_succ_row_zero]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have key : x l * (List.ofFn fun a : Fin s => ∑ m, (c a.succ m : R) * x m).prod =
        x l * (List.ofFn fun a : Fin s =>
          ∑ m : Fin s, (c a.succ (l.succAbove m) : R) * x (l.succAbove m)).prod := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map]
      rw [← mul_prod_add_central_mul (x l) (hx2 l)
        (fun a : Fin s => ∑ m : Fin s, (c a.succ (l.succAbove m) : R) * x (l.succAbove m))
        (fun a : Fin s => (c a.succ l : R)) (fun a r => hcen _ r) ?_ (List.finRange s)]
      · refine congrArg (fun L : List R => x l * L.prod) (List.map_congr_left fun a _ => ?_)
        rw [Fin.sum_univ_succAbove _ l, add_comm]
      · intro a
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← mul_assoc, hcen, mul_assoc, hx, mul_neg, mul_assoc]
    have h := ih (fun m => x (l.succAbove m)) (c.submatrix Fin.succ l.succAbove)
      (fun i j => hx _ _) (fun i => hx2 _)
    simp only [Matrix.submatrix_apply] at h
    rw [mul_assoc, key, h, ← mul_assoc (x l), hcen, mul_assoc, mul_prod_succAbove x hx l]
    rcases neg_one_pow_eq_or R (l : ℕ) with h' | h' <;> simp [h', mul_assoc]

end CartanDetection
