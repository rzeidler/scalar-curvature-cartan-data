module
public import CartanDetection.Lib.IsotropyToral
public import CartanDetection.Lib.SubgroupTangent
public import CartanDetection.Lib.Roots
public import CartanDetection.Lib.CoverDifferential

/-! The differential of the spin isotropy cover identifies its Lie algebra with 𝔨. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

/-- The covering differential at the identity. -/
def coverD : (spinCover P).H.E →L[ℝ] P.group.E :=
  (spinCover P).q.groupLieAlgebraMap (model (spinCover P).H.E) (model P.group.E)

theorem coverD_apply (w : (spinCover P).H.E) :
    coverD P w = mfderiv (model (spinCover P).H.E) (model P.group.E) (spinCover P).q 1 w :=
  (spinCover P).q.groupLieAlgebraMap_apply (model (spinCover P).H.E) w

theorem coverD_injective : Function.Injective (coverD P) := by
  let C := spinCover P
  have h := injective_mfderiv_one C.q C.smooth (U := {C.z}ᶜ) isClosed_singleton.isOpen_compl
    C.nontrivial.symm fun x hx h => ((C.kernel x).1 h).resolve_right hx
  intro a b hab
  exact h (((coverD_apply P a).symm.trans hab).trans (coverD_apply P b))

def coverMorphism : ContMDiffMonoidMorphism (model (spinCover P).H.E) (model P.group.E) ∞
    (spinCover P).H.G P.group.G where
  toMonoidHom := (spinCover P).q
  contMDiff_toFun := (spinCover P).smooth

theorem coverD_bracket (a b : (spinCover P).H.E) :
    coverD P (groupBracket (spinCover P).H a b) = groupBracket P.group (coverD P a) (coverD P b) :=
  (coverMorphism P).groupLieAlgebraMap_lie a b

theorem coverD_mem (w : (spinCover P).H.E) : coverD P w ∈ sigmaEigenspace P 1 := by
  rw [mem_sigmaEigenspace_one, dsigma_apply, coverD_apply]
  have hfun : (P.sigma : P.group.G → P.group.G) ∘ (spinCover P).q = (spinCover P).q :=
    funext fun h => ((spinCover P).image _).mp ⟨h, rfl⟩
  have hc := mfderiv_comp_apply_of_eq (I := model (spinCover P).H.E) (I' := model P.group.E)
    (I'' := model P.group.E) (g := (P.sigma : P.group.G → P.group.G)) (1 : (spinCover P).H.G)
    (P.sigmaSmooth.mdifferentiable (by simp) _) ((spinCover P).smooth.mdifferentiable (by simp) _)
    (map_one _) w
  rw [hfun] at hc
  exact hc.symm

theorem finrank_cover : Module.finrank ℝ (spinCover P).H.E = Module.finrank ℝ (sigmaEigenspace P 1) := by
  have h1 : Module.finrank ℝ (spinCover P).H.E =
      Module.finrank ℝ (lieSubalgebraOfSubgroup (I := model P.group.E) P.isotropy).toSubmodule := by
    unfold spinCover
    by_cases h : Subsingleton P.tangentPart
    · rw [dite_eq_left h]; rfl
    · rw [dite_eq_right h]; rfl
  rw [h1, ← isotropyLie_eq, finrank_subgroupLie P.group P.isotropy P.isotropyLieData]

theorem range_coverD : LinearMap.range (coverD P).toLinearMap = sigmaEigenspace P 1 := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨w, rfl⟩; exact coverD_mem P w
  · rw [LinearMap.finrank_range_of_inj (coverD_injective P), finrank_cover]

end CartanDetection
