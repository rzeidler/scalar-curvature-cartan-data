module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! The sign estimate for the orthogonal blocks in the twisted Weyl differential. -/
@[expose] public section
noncomputable section
namespace CartanDetection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For an orthogonal action, det(1 − A) is nonnegative, including on a
zero-dimensional block. No compatibility of the chart norm with B is needed. -/
theorem det_one_sub_nonneg (B : LinearMap.BilinForm ℝ E)
    (hB : ∀ v ≠ 0, 0 < B v v) (A : E →L[ℝ] E) (hA : ∀ v, B (A v) (A v) = B v v) :
    0 ≤ (1 - A).det := by
  let f (r : ℝ) := (1 - r • A).det
  have hf : Continuous f := ContinuousLinearMap.continuous_det.comp
    (continuous_const.sub (continuous_id.smul continuous_const))
  have hf0 : f 0 = 1 := by simp [f, ContinuousLinearMap.det]
  have hf1 : f 1 = (1 - A).det := by simp [f]
  by_contra! hn
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) by rw [hf1, hf0]; exact ⟨hn.le, zero_le_one⟩)
  have hr1 : r ≠ 1 := fun e => hn.ne (by simpa [e, hf1] using hz)
  have hk := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  change v - r • A v = 0 at hv
  have eqv := sub_eq_zero.mp hv
  have h := congrArg (fun w => B w w) eqv
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hA] at h
  have hr' := hr.2.lt_of_ne hr1
  have hpos := hB v hv0
  nlinarith [mul_pos (sub_pos.mpr hr') (mul_pos (by linarith [hr.1] : 0 < 1+r) hpos)]

end CartanDetection
