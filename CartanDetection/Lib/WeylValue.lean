module
public import CartanDetection.Lib.WeylRegular
import TauCeti.Geometry.Manifold.Sard.EqualDimension
import TauCeti.Geometry.Manifold.RegularValue.Covering

/-! There is an attained regular value with finite fibre. Sard alone does not
give attainment: use the local inverse at the regular point first. -/
@[expose] public section
noncomputable section
open Manifold TauCeti
open scoped ContDiff Manifold Topology
namespace CartanDetection.WeylBlock
variable {X : SymmetricSpace} (P : Presentation X)

theorem regularValue_exists :
    letI := (torusData P).chartedSpace
    let ψ := (twistedWeylMap P).val
    ∃ y ∈ Set.range ψ, IsRegularValue ((model (FlagManifold.E P)).prod (model (torusModel P)))
      (model P.group.E) ψ y ∧ (ψ ⁻¹' {y}).Finite := by
  let := (torusData P).chartedSpace
  let := (torusData P).lieGroup
  let ψ := (twistedWeylMap P).val
  have hd : Module.finrank ℝ (FlagManifold.E P × torusModel P) = P.group.dim := by
    rw [Module.finrank_prod]
    exact Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup
      (model P.group.E) (isotropyTorus P) (FlagManifold.closedTorus P)
  have hs := twistedWeylMap_smooth P
  obtain ⟨t, ht⟩ := regularPoint_exists P
  have hl := ht.isLocalDiffeomorphAt hd hs (by simp) BoundarylessManifold.isInteriorPoint
  have hr : Set.range ψ ∈ 𝓝 (ψ ((1 : P.group.G),t)) :=
    Filter.mem_of_superset (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
      fun _ hy => ⟨_, hl.localInverse_right_inv hy⟩
  have hdense := dense_isRegularValue hd (hs.mdifferentiable (by simp))
  obtain ⟨y, hmem, hreg⟩ := mem_closure_iff_nhds.mp (hdense _) _ hr
  exact ⟨y, hmem, hreg, hreg.finite_preimage hd ψ.continuous⟩

end CartanDetection.WeylBlock
