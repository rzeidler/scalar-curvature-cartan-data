module
public import CartanDetection.Lib.OrdinaryWallImages
public import CartanDetection.Lib.ThinImages
public import CartanDetection.Lib.CorootPeriods

/-! Reduction of fixed-group connectedness to the off-wall local polar theorem.
All affine wall images, including ones at the outer boundary, are now known
unconditionally to be thin in the quotient charts. -/
@[expose] public section
noncomputable section
namespace CartanDetection.Helgason
open Manifold TauCeti TauCeti.Lie Set
open scoped Manifold ContDiff
variable (U : CompactLie) [SimplyConnectedSpace U.G]
    (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
local notation "P" => ToralSystemData.pairing (ordinaryRoots U s)

def OffWalls (x : radialDirections U s) := ∀ i, restriction U s P i ≠ 0 → ∀ k : ℤ, x ∉ WallSet U s i k

/-- An off-wall point of the closed box lies in the open box. -/
theorem mem_box_of_offWalls {x : radialDirections U s} (hx : x ∈ closure (rootBox U s P)) (h : OffWalls U s x) : x ∈ rootBox U s P := by
  apply mem_iInter.mpr; intro i
  let r := restriction U s P i
  have hcl : IsClosed (r ⁻¹' Icc (-(1/2)) (1/2)) := isClosed_Icc.preimage r.continuous_of_finiteDimensional
  have hb := closure_minimal (show rootBox U s P ⊆ r ⁻¹' Icc (-(1/2)) (1/2) from fun v hv => Ioo_subset_Icc_self (mem_iInter.mp hv i)) hcl hx
  change -(1/2) ≤ r x ∧ r x ≤ 1/2 at hb
  change -(1/2) < r x ∧ r x < 1/2
  by_cases he : r = 0
  · simp [he]
  · have hm := h i he (-1); have hp := h i he 1
    change ¬ 2 * r x = ((-1 : ℤ) : ℝ) at hm
    change ¬ 2 * r x = ((1 : ℤ) : ℝ) at hp
    push_cast at hm hp; constructor <;> by_contra! hf <;> first | exact hm (by linarith) | exact hp (by linarith)

/-- No singular-value codimension assumption: the sole remaining hypothesis
is the local homeomorphism at nonresonant parameters of the actual map. -/
theorem fixed_pathConnected_of_offWall_local (inv : Function.Involutive s)
    (reg : IsLocalHomeomorphOn (boxPolar U s P) {z | OffWalls U s z.2.val}) : PathConnectedSpace (fixed U s) := by
  letI := Subgroup.quotientChartedSpaceOfIsClosed (model U.E) (fixedClosed U s)
  let a := radialDirections U s
  let F := boxPolar U s P
  let ι := {i : (ordinaryRoots U s).index // restriction U s P i ≠ 0} × ℤ
  let W (w : ι) := polar U s a '' (univ ×ˢ WallSet U s w.1.val w.2)
  apply fixed_pathConnected_of_ordinary_walls U s inv
  apply ThinInCharts.of_subset_iUnion (S := W) _ (fun w => ordinary_wall_thin U s inv w.1.val w.2 w.1.prop)
  rintro _ ⟨z,hz,rfl⟩
  have h : ¬ OffWalls U s z.2.val := fun hr => hz (reg z hr)
  simp only [OffWalls,not_forall,Classical.not_imp,not_not] at h
  obtain ⟨i,hi,k,hk⟩ := h
  exact mem_iUnion.mpr ⟨(⟨i,hi⟩,k),(mem_image_of_mem _ (show (z.1,z.2.val) ∈ univ ×ˢ WallSet U s i k from ⟨trivial,hk⟩))⟩

end CartanDetection.Helgason
