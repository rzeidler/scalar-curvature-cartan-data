module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Perm.Lattice
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Cast.Commute
public import Mathlib.Data.Nat.Cast.Basic

/-! Products of pairwise anticommuting elements: reordering changes the product by a sign, and
`(a + b)(a - b) = -2ab` for anticommuting square-zero elements. Used for the products of odd
classes in the twisted Weyl pullback. -/
@[expose] public section
namespace CartanDetection

variable {R : Type*} [Ring R]

/-- Reordering a product of pairwise anticommuting elements changes it at most by a sign. -/
theorem prod_perm_sign {l l' : List R} (h : l.Perm l')
    (hl : ∀ x ∈ l, ∀ y ∈ l, x * y = -(y * x)) : l.prod = l'.prod ∨ l.prod = -l'.prod := by
  induction h with
  | nil => exact Or.inl rfl
  | cons x p ih =>
    rcases ih (fun a ha b hb => hl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      with h | h
    · exact Or.inl (by rw [List.prod_cons, List.prod_cons, h])
    · exact Or.inr (by rw [List.prod_cons, List.prod_cons, h, mul_neg])
  | swap x y l =>
    refine Or.inr ?_
    have hxy : y * x = -(x * y) := hl y (by simp) x (by simp)
    rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons, ← mul_assoc, hxy,
      neg_mul, mul_assoc]
  | @trans l₁ l₂ l₃ p q ih₁ ih₂ =>
    have hl₂ : ∀ x ∈ l₂, ∀ y ∈ l₂, x * y = -(y * x) :=
      fun a ha b hb => hl a (p.mem_iff.mpr ha) b (p.mem_iff.mpr hb)
    rcases ih₁ hl with h₁ | h₁ <;> rcases ih₂ hl₂ with h₂ | h₂
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inr (h₁.trans h₂)
    · exact Or.inr (h₁.trans (congrArg _ h₂))
    · exact Or.inl (h₁.trans ((congrArg _ h₂).trans (neg_neg _)))

/-- `(a + b)(a - b) = -2ab` for anticommuting elements of square zero. -/
theorem add_mul_sub_of_anticomm {a b : R} (ha : a * a = 0) (hb : b * b = 0)
    (hab : b * a = -(a * b)) : (a + b) * (a - b) = -(2 * (a * b)) := by
  rw [add_mul, mul_sub, mul_sub, ha, hb, hab, zero_sub, sub_zero, two_mul, neg_add]

/-- Equality up to sign. -/
def SignEq (x y : R) : Prop := x = y ∨ x = -y

namespace SignEq
variable {x y z : R}

theorem refl (x : R) : SignEq x x := Or.inl rfl

theorem of_eq (h : x = y) : SignEq x y := Or.inl h

theorem symm (h : SignEq x y) : SignEq y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

theorem trans (h : SignEq x y) (h' : SignEq y z) : SignEq x z := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.trans h')
  · exact Or.inr (h.trans h')
  · exact Or.inr (h.trans (congrArg _ h'))
  · exact Or.inl (h.trans ((congrArg _ h').trans (neg_neg _)))

theorem neg_right (h : SignEq x y) : SignEq x (-y) := by
  rcases h with h | h
  · exact Or.inr (by rw [h, neg_neg])
  · exact Or.inl h

theorem mul_left (c : R) (h : SignEq x y) : SignEq (c * x) (c * y) := by
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, mul_neg])

theorem mul_right (c : R) (h : SignEq x y) : SignEq (x * c) (y * c) := by
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, neg_mul])

end SignEq

/-- An element anticommuting with every entry of a list commutes with the product up to sign. -/
theorem mul_prod_signEq (x : R) (l : List R) (h : ∀ y ∈ l, x * y = -(y * x)) :
    SignEq (x * l.prod) (l.prod * x) := by
  induction l with
  | nil => exact Or.inl (by rw [List.prod_nil, mul_one, one_mul])
  | cons y l ih =>
    have h1 : x * (y :: l).prod = -(y * (x * l.prod)) := by
      rw [List.prod_cons, ← mul_assoc, h y (by simp), neg_mul, mul_assoc]
    have h2 := (ih fun z hz => h z (List.mem_cons_of_mem _ hz)).mul_left y
    rw [h1, List.prod_cons, mul_assoc]
    exact h2.symm.neg_right.symm

section Pairs
variable (S : AddSubgroup R) (hS : ∀ x ∈ S, ∀ y ∈ S, x * y = -(y * x))
  (h2 : ∀ a : R, a + a = 0 → a = 0)
include hS

theorem prod_perm_signEq {ι : Type*} {l l' : List ι} (h : l.Perm l') (f : ι → R)
    (hf : ∀ i, f i ∈ S) : SignEq (l.map f).prod (l'.map f).prod :=
  prod_perm_sign (h.map f) fun x hx y hy => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact hS _ (hf i) _ (hf j)

include h2 in
theorem sq_zero_of_mem {x : R} (hx : x ∈ S) : x * x = 0 :=
  h2 _ (by nth_rewrite 1 [hS x hx x hx]; exact neg_add_cancel _)

omit hS in
theorem cast_mul_aux (p q : ℕ) (u X : R) :
    (p : R) * u * ((q : R) * X) = ((q * p : ℕ) : R) * (u * X) := by
  rw [Nat.cast_mul, mul_assoc, ← mul_assoc u, ← (Nat.cast_commute q u).eq, mul_assoc, ← mul_assoc,
    (Nat.cast_commute p (q : R)).eq]

include h2 in
/-- The product of the pairs `(a_j + b_j)(a_j - b_j)`, up to sign, is `2^m` times the product of
the `a_j` times the product of the `b_j`. -/
theorem prod_pairs_signEq {ι : Type*} (a b : ι → R) (ha : ∀ j, a j ∈ S) (hb : ∀ j, b j ∈ S)
    (l : List ι) :
    SignEq (l.map fun j => (a j + b j) * (a j - b j)).prod
      (((2 ^ l.length : ℕ) : R) * ((l.map a).prod * (l.map b).prod)) := by
  induction l with
  | nil => exact Or.inl (by simp)
  | cons j l ih =>
    have e1 : (a j + b j) * (a j - b j) = -(((2 : ℕ) : R) * (a j * b j)) := by
      rw [Nat.cast_ofNat]
      exact add_mul_sub_of_anticomm (sq_zero_of_mem S hS h2 (ha j))
        (sq_zero_of_mem S hS h2 (hb j)) (hS _ (hb j) _ (ha j))
    have hsw := (mul_prod_signEq (b j) (l.map a) fun y hy => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact hS _ (hb j) _ (ha i))
    have e2 : SignEq (a j * b j * ((l.map a).prod * (l.map b).prod))
        (a j * (l.map a).prod * (b j * (l.map b).prod)) := by
      have := ((hsw.mul_right (l.map b).prod).mul_left (a j))
      simpa only [mul_assoc] using this
    have e3 := (ih.mul_left ((a j + b j) * (a j - b j)))
    rw [List.map_cons, List.prod_cons]
    refine e3.trans ?_
    rw [e1, neg_mul, cast_mul_aux, List.length_cons, List.map_cons, List.map_cons, List.prod_cons,
      List.prod_cons, pow_succ]
    exact (e2.mul_left _).symm.neg_right.symm

omit hS in
theorem prod_map_flatMap_pair {ι κ : Type*} (f : κ → R) (g g' : ι → κ) (l : List ι) :
    ((l.flatMap fun j => [g j, g' j]).map f).prod = (l.map fun j => f (g j) * f (g' j)).prod := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

include h2 in
/-- The product over all indices of `A i + B i`, where an involution `τ` fixes `A` and negates
`B`, in terms of one representative of each two-element orbit. -/
theorem prod_orbits_signEq {n q : ℕ} (A B : Fin n → R) (hA : ∀ i, A i ∈ S) (hB : ∀ i, B i ∈ S)
    (τ : Fin n → Fin n) (hτ : Function.Involutive τ) (c : Fin q ↪ Fin n)
    (hc : ∀ i, i ∈ Set.range c ↔ τ i ∉ Set.range c ∧ τ i ≠ i)
    (hAτ : ∀ i, A (τ i) = A i) (hBτ : ∀ i, B (τ i) = -B i)
    (reps : List (Fin n)) (hreps : reps.Nodup) (hmem : ∀ i, i ∈ reps ↔ i ∉ Set.range c) :
    SignEq ((List.finRange n).map fun i => A i + B i).prod
      (((2 ^ q : ℕ) : R) *
        ((reps.map A).prod * ((List.finRange q).map fun j => B (c j)).prod)) := by
  classical
  let F := (List.finRange n).filter (fun i => τ i = i)
  let pr := (List.finRange q).flatMap (fun j => [c j, τ (c j)])
  have h1 (j : Fin q) : τ (c j) ∉ Set.range c ∧ τ (c j) ≠ c j := (hc (c j)).mp ⟨j, rfl⟩
  have h3 (i : Fin n) (hi : i ∉ Set.range c) (hne : τ i ≠ i) : τ i ∈ Set.range c :=
    (hc (τ i)).mpr ⟨by rw [hτ i]; exact hi, by rw [hτ i]; exact hne.symm⟩
  have hF (i : Fin n) : i ∈ F ↔ τ i = i := by simp [F]
  have hpr (i : Fin n) : i ∈ pr ↔ ∃ j, i = c j ∨ i = τ (c j) := by simp [pr]
  have hFnd : F.Nodup := (List.nodup_finRange n).filter _
  have hprnd : pr.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact (h1 j).2.symm
    · refine (List.nodup_finRange q).imp fun {j j'} hjj' => ?_
      refine List.disjoint_left.mpr fun x hx hx' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      · exact hjj' (c.injective h)
      · exact (h1 j').1 ⟨j, h⟩
      · exact (h1 j).1 ⟨j', h.symm⟩
      · exact hjj' (c.injective (hτ.injective h))
  have hdisj : List.Disjoint F pr := by
    refine List.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨j, h | h⟩ := (hpr x).mp hx'
    · subst h; exact (h1 j).2 ((hF _).mp hx)
    · subst h
      have := (hF _).mp hx
      rw [hτ] at this
      exact (h1 j).2 this.symm
  have perm1 : (List.finRange n).Perm (F ++ pr) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
      (List.Nodup.append hFnd hprnd hdisj)).mpr fun i => ?_
    simp only [List.mem_finRange, List.mem_append, true_iff, hF, hpr]
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      exact Or.inr ⟨j, Or.inl rfl⟩
    · by_cases hne : τ i = i
      · exact Or.inl hne
      · obtain ⟨j, hj⟩ := h3 i hi hne
        exact Or.inr ⟨j, Or.inr (by rw [hj, hτ])⟩
  let tc := (List.finRange q).map fun j => τ (c j)
  have htc (i : Fin n) : i ∈ tc ↔ ∃ j, τ (c j) = i := by simp [tc]
  have perm2 : reps.Perm (F ++ tc) := by
    have hnd : (F ++ tc).Nodup := by
      refine List.Nodup.append hFnd ((List.nodup_finRange q).map
        fun j j' h => c.injective (hτ.injective h)) ?_
      refine List.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨j, rfl⟩ := (htc x).mp hx'
      have := (hF _).mp hx
      rw [hτ] at this
      exact (h1 j).2 this.symm
    refine (List.perm_ext_iff_of_nodup hreps hnd).mpr fun i => ?_
    rw [hmem, List.mem_append, hF, htc]
    constructor
    · intro hi
      by_cases hne : τ i = i
      · exact Or.inl hne
      · obtain ⟨j, hj⟩ := h3 i hi hne
        exact Or.inr ⟨j, by rw [hj, hτ]⟩
    · rintro (h | ⟨j, rfl⟩)
      · rintro ⟨j, rfl⟩
        exact (h1 j).2 h
      · exact (h1 j).1
  have hf (i : Fin n) : A i + B i ∈ S := S.add_mem (hA i) (hB i)
  have e1 := prod_perm_signEq S hS perm1 (fun i => A i + B i) hf
  have eF : F.map (fun i => A i + B i) = F.map A := List.map_congr_left fun i hi => by
    have hfix := (hF i).mp hi
    have hb := hBτ i
    rw [hfix] at hb
    have : B i = 0 := h2 _ (by nth_rewrite 1 [hb]; exact neg_add_cancel _)
    rw [this, add_zero]
  have ePr : (pr.map fun i => A i + B i).prod =
      ((List.finRange q).map fun j =>
        (A (c j) + B (c j)) * (A (c j) - B (c j))).prod := by
    rw [prod_map_flatMap_pair]
    refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
    rw [hAτ, hBτ, sub_eq_add_neg]
  have e2 := prod_pairs_signEq S hS h2 (fun j => A (c j)) (fun j => B (c j))
    (fun j => hA _) (fun j => hB _) (List.finRange q)
  rw [List.length_finRange] at e2
  have e3 := prod_perm_signEq S hS perm2 A hA
  have eTc : (tc.map A).prod = ((List.finRange q).map fun j => A (c j)).prod := by
    refine congrArg List.prod ?_
    rw [List.map_map]
    exact List.map_congr_left fun j _ => hAτ _
  rw [List.map_append, List.prod_append, eTc] at e3
  rw [List.map_append, List.prod_append, eF, ePr] at e1
  refine e1.trans (((e2.mul_left _).trans (SignEq.of_eq ?_)).trans
    (((e3.mul_right _).mul_left _)).symm)
  rw [← mul_assoc, ← (Nat.cast_commute (2 ^ q) (F.map A).prod).eq, mul_assoc, mul_assoc]

end Pairs

end CartanDetection
