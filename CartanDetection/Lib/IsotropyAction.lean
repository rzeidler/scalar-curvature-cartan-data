module
public import CartanDetection.Lib.Isotropy
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Projection
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Proper
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic

/-! The special orthogonal isotropy representation on the negative eigenspace of dσ. -/
@[expose] public section
noncomputable section
open Manifold TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

/-- The ±1 eigenspaces of the differential of σ are 𝔨 (+1) and 𝔭 (-1). -/
def sigmaEigenspace (s : ℝ) : Submodule ℝ P.group.E :=
  let S : P.group.E →ₗ[ℝ] P.group.E :=
    (P.sigma.toMonoidHom.groupLieAlgebraMap (model P.group.E) (model P.group.E)).toLinearMap
  (S - s • LinearMap.id).ker

namespace Presentation

abbrev tangentPart := sigmaEigenspace P (-1)
def tangentQuadratic : QuadraticForm ℝ P.tangentPart :=
  let B : LinearMap.BilinForm ℝ P.group.E := P.B
  (B.restrict P.tangentPart).toQuadraticMap

theorem tangentQuadratic_pos : P.tangentQuadratic.PosDef :=
  fun _ hv => P.posB _ fun h => hv (Subtype.ext h)

abbrev adj (g : P.group.G) : P.group.E →L[ℝ] P.group.E :=
  adjointContinuousLinearMap (I := model P.group.E) g

theorem adj_mem (k : P.isotropy) (v : P.group.E) (hv : v ∈ P.tangentPart) :
    P.adj k v ∈ P.tangentPart := by
  let I := model P.group.E
  let S : P.group.E →L[ℝ] P.group.E := P.sigma.toMonoidHom.groupLieAlgebraMap I I
  have hin : S v = -v := by
    change S v - (-1 : ℝ) • v = 0 at hv
    simpa only [neg_one_smul] using sub_eq_zero.mp hv
  have eq := P.sigma.toMonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap
    (I := I) (J := I) (k : P.group.G) v
  change S (P.adj k v) = P.adj (P.sigma k) (S v) at eq
  rw [show P.sigma k = k from k.prop, hin, map_neg] at eq
  change S (P.adj k v) - (-1 : ℝ) • P.adj k v = 0
  rw [neg_one_smul, sub_eq_zero]
  exact eq

/-- The restricted adjoint action as linear endomorphisms. -/
def isotropyEnd : P.isotropy →* Module.End ℝ P.tangentPart where
  toFun k := (P.adj k).toLinearMap.restrict (P.adj_mem k)
  map_one' := by ext v; change P.adj 1 v = v; rw [adj, adjointContinuousLinearMap_one]; rfl
  map_mul' g h := by
    ext v
    change P.adj (g.val * h.val) v = P.adj g (P.adj h v)
    rw [adj, adjointContinuousLinearMap_mul]; rfl

def isotropyEquiv : P.isotropy →* (P.tangentPart ≃ₗ[ℝ] P.tangentPart) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ P.tangentPart).toMonoidHom.comp
    P.isotropyEnd.toHomUnits

theorem isotropyEquiv_apply (k : P.isotropy) (v : P.tangentPart) :
    ((P.isotropyEquiv k v : P.tangentPart) : P.group.E) = P.adj k v := rfl

theorem continuous_isotropyEquiv : Continuous P.isotropyEquiv := by
  have : IsModuleTopology ℝ P.tangentPart := isModuleTopologyOfFiniteDimensional
  have h : Continuous (fun k : P.isotropy => (P.isotropyEquiv k).toLinearMap) := by
    apply ((Module.finBasis ℝ P.tangentPart).continuous_iff_apply _).mpr
    intro i
    apply Continuous.subtype_mk
    exact ((contMDiff_adjointContinuousLinearMap (I := model P.group.E)).continuous.clm_apply
      continuous_const).comp continuous_subtype_val
  exact TauCeti.continuous_linearEquiv_iff.mpr ⟨h, by simpa only [Function.comp_def, map_inv] using h.comp continuous_inv⟩

theorem isotropyEquiv_orthogonal (k : P.isotropy) :
    P.isotropyEquiv k ∈ TauCeti.QuadraticMap.orthogonalGroup P.tangentQuadratic := by
  apply TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr
  intro v
  change P.B (P.adj k v) (P.adj k v) = P.B _ _
  have he := adjointContinuousLinearMap_apply (I := model P.group.E) (k : P.group.G) (v : P.group.E)
  have hf : ⇑(conjDiffeomorph (I := model P.group.E) (n := 1) (k : P.group.G)) =
      fun h => (k : P.group.G) * h * (k : P.group.G)⁻¹ := funext (conjDiffeomorph_apply (k : P.group.G))
  rw [hf] at he
  exact (congrArg (fun w : P.group.E => P.B w w) he).trans (P.adInvariant k _ _)

theorem isotropyEquiv_det (k : P.isotropy) : LinearEquiv.det (P.isotropyEquiv k) = 1 := by
  let d := LinearEquiv.det.comp P.isotropyEquiv
  have hc : Continuous d := TauCeti.continuous_linearEquiv_det.comp P.continuous_isotropyEquiv
  have hm (g : P.isotropy) : d g ∈ ({1, -1} : Set ℝˣ) := by
    let hnd := P.tangentQuadratic_pos.anisotropic.nondegenerate
    have he := TauCeti.QuadraticMap.orthogonalDet_sq (QuadraticMap.nondegenerate_polar_iff.mpr hnd).1
      ⟨_, P.isotropyEquiv_orthogonal g⟩
    rw [QuadraticMap.orthogonalDet_apply] at he
    change d g ^ 2 = 1 at he
    rcases sq_eq_one_iff.mp (congrArg (fun u : ℝˣ => (u : ℝ)) he) with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  have h := isPreconnected_univ.constant_of_mapsTo ((Set.finite_singleton (-1 : ℝˣ)).insert 1).isDiscrete
    hc.continuousOn (fun g _ => hm g) (Set.mem_univ k) (Set.mem_univ 1)
  exact h.trans d.map_one

def isotropySO : P.isotropy →ₜ* TauCeti.QuadraticMap.specialOrthogonalGroup P.tangentQuadratic :=
  ⟨P.isotropyEquiv.codRestrict _ (fun k => TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mpr
    ⟨P.isotropyEquiv_orthogonal k, P.isotropyEquiv_det k⟩),
    P.continuous_isotropyEquiv.subtype_mk _⟩

end Presentation
end CartanDetection
