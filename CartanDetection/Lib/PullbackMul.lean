module
public import CartanDetection.Lib.OddChernCalculus

/-! Pullback is a ring homomorphism of de Rham algebras. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
variable (f : M → M') (hf : ContMDiff I I' ∞ f)

theorem map_wedge {k l : ℕ} (a : deRhamCohomology I' M' k) (b : deRhamCohomology I' M' l) :
    deRhamCohomology.map f hf (k + l) (deRhamCohomology.wedge I' M' k l a b) =
      deRhamCohomology.wedge I M k l (deRhamCohomology.map f hf k a)
        (deRhamCohomology.map f hf l b) := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I' k a
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective I' l b
  rw [deRhamCohomology.wedge_mk, deRhamCohomology.map_mk, deRhamCohomology.map_mk,
    deRhamCohomology.map_mk, deRhamCohomology.wedge_mk]
  congr 1
  apply Subtype.ext
  rw [closedForms.coe_mpullback]
  refine (SmoothForm.mpullback_wedge f hf φ.1 ψ.1).trans ?_
  change SmoothForm.wedge _ _ = SmoothForm.wedge (closedForms.mpullback f hf k φ).1
    (closedForms.mpullback f hf l ψ).1
  rw [closedForms.coe_mpullback, closedForms.coe_mpullback]

theorem pullback_of_mul_of {k l : ℕ} (a : deRhamCohomology I' M' k)
    (b : deRhamCohomology I' M' l) :
    pullback f hf (DirectSum.of _ k a * DirectSum.of _ l b) =
      pullback f hf (DirectSum.of _ k a) * pullback f hf (DirectSum.of _ l b) := by
  rw [DirectSum.of_mul_of, pullback, DirectSum.lmap_of, DirectSum.lmap_of, DirectSum.lmap_of,
    DirectSum.of_mul_of]
  exact congrArg _ (map_wedge f hf a b)

/-- Pullback is multiplicative. -/
theorem pullback_mul (a b : deRhamAlgebra I' M') :
    pullback f hf (a * b) = pullback f hf a * pullback f hf b := by
  induction a using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul]
  | of k a =>
    induction b using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, mul_add]
    | of l b => exact pullback_of_mul_of f hf a b

theorem map_const (r : ℝ) :
    deRhamCohomology.map f hf 0 (deRhamCohomology.const I' M' r) =
      deRhamCohomology.const I M r := by
  rw [deRhamCohomology.const_eq_mk, deRhamCohomology.const_eq_mk, deRhamCohomology.map_mk]
  congr 1
  apply (closedFormsZeroEquiv I M).injective
  ext x
  rw [closedFormsZeroEquiv_apply, LinearEquiv.apply_symm_apply, closedForms.coe_mpullback,
    SmoothForm.coe_mpullback, coe_closedFormsZeroEquiv_symm_apply]
  refine (mpullback_apply f _ x 0).trans ?_
  rw [RoughForm.ofFunction_apply]
  rfl

theorem pullback_one : pullback f hf (1 : deRhamAlgebra I' M') = 1 := by
  change pullback f hf (DirectSum.of _ 0 (GradedMonoid.GOne.one)) = DirectSum.of _ 0 _
  rw [pullback, DirectSum.lmap_of]
  exact congrArg _ (map_const f hf 1)

theorem pullback_list_prod (l : List (deRhamAlgebra I' M')) :
    pullback f hf l.prod = (l.map (pullback f hf)).prod := by
  induction l with
  | nil => exact pullback_one f hf
  | cons a l ih => rw [List.prod_cons, pullback_mul, ih, List.map_cons, List.prod_cons]

end CartanDetection
