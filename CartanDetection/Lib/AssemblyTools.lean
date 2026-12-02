module
public import CartanDetection.Lib.TopIntegral
public import CartanDetection.Lib.PullbackMul
public import CartanDetection.Lib.WeightTransgression
public import CartanDetection.Lib.OddCharacterInvariant

/-! General tools for assembling the degree argument: classes of real parts commute with
pullback, and products with a homogeneous class only see one component. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [FiniteDimensional ℝ E']

/-- The sum defining `reCl` may be extended to any larger range. -/
theorem reCl_eq_sum_range (z : FormAlg I M ℂ) {N : ℕ} (hN : finrank ℝ E + 1 ≤ N) :
    reCl z = ∑ n ∈ Finset.range N,
      DirectSum.of (deRhamCohomology I M) n (closedClass (SmoothForm.mapCoeff reC (z n))) := by
  refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hn) hN)) fun n _ hn => ?_
  exact of_eq_zero_of_lt (by rw [Finset.mem_range] at hn; omega) _

/-- Classes of real parts commute with pullback. -/
theorem reCl_pullAlg (f : M → M') (hf : ContMDiff I I' ∞ f) {z : FormAlg I' M' ℂ}
    (hz : z ∈ realClosed) : reCl (pullAlg f hf z) = pullback f hf (reCl z) := by
  rw [reCl_eq_sum_range (pullAlg f hf z) (le_max_left _ (finrank ℝ E' + 1)),
    reCl_eq_sum_range z (le_max_right (finrank ℝ E + 1) _), map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc := reC_component_closed hz.2 n
  have h1 : SmoothForm.mapCoeff reC ((pullAlg f hf z) n) =
      SmoothForm.mpullback f hf (SmoothForm.mapCoeff reC (z n)) :=
    (congrArg (SmoothForm.mapCoeff reC) (pullAlg_apply f hf z n)).trans
      (SmoothForm.mpullback_mapCoeff reC f hf (z n)).symm
  rw [h1, ← map_closedClass f hf hc]
  exact (DirectSum.lmap_of _ _ _).symm

/-- If the components of `a` below degree `m` vanish, the product with a class of
complementary degree only sees the component of degree `m`. -/
theorem mul_of_eq_of_lowest {a : deRhamAlgebra I M} {m j : ℕ} (hmj : m + j = finrank ℝ E)
    (ha : ∀ k, k < m → a k = 0) (x : deRhamCohomology I M j) :
    a * DirectSum.of (deRhamCohomology I M) j x =
      DirectSum.of (deRhamCohomology I M) m (a m) * DirectSum.of (deRhamCohomology I M) j x := by
  classical
  have key : ∀ k, DirectSum.of (deRhamCohomology I M) k (a k) *
      DirectSum.of (deRhamCohomology I M) j x =
      if k = m then DirectSum.of (deRhamCohomology I M) m (a m) *
        DirectSum.of (deRhamCohomology I M) j x else 0 := by
    intro k
    split_ifs with h
    · subst h; rfl
    · rcases lt_or_gt_of_ne h with h' | h'
      · rw [ha k h', map_zero, zero_mul]
      · rw [DirectSum.of_mul_of]
        exact of_eq_zero_of_lt (by omega) _
  conv_lhs => rw [← DirectSum.sum_support_of a]
  rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ => key k, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [DFinsupp.notMem_support_iff.mp h, map_zero, zero_mul]

end CartanDetection
