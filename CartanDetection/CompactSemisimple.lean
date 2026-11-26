module
public import CartanDetection.GeometryBase
public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Geometry.Lie.Adjoint.Compact
public import TauCeti.Geometry.Symplectic.Coadjoint.LieGroup
public import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-! A compact simply connected Lie group has semisimple Lie algebra. A covector
annihilating brackets gives a closed left-invariant one-form. Its primitive
has a critical point, where evaluation on all left-invariant fields forces the
original covector to vanish. This rules out the central factor of a compact
Lie algebra without assuming a global splitting of the group. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie LieAlgebra Set
open scoped Manifold ContDiff
namespace CartanDetection.CompactLie
variable (U : CompactLie) [SimplyConnectedSpace U.G]
local notation "I₀" => model U.E
local notation "𝔲" => LeftInvariantDerivation I₀ U.G
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

theorem bracket_annihilator_zero (ν : Module.Dual ℝ (GroupLieAlgebra I₀ U.G))
    (hν : ∀ x y : GroupLieAlgebra I₀ U.G, ν ⁅x,y⁆ = 0) : ν = 0 := by
  have hz : ν.leftInvariantKirillovForm = 0 := by
    apply SmoothBundleForm.ext_eval₂
    intro g v w
    obtain ⟨x,rfl⟩ := exists_mulInvariantVectorField_eq v
    obtain ⟨y,rfl⟩ := exists_mulInvariantVectorField_eq w
    rw [ν.eval₂_leftInvariantKirillovForm_mulInvariantVectorField x y g,hν]
    simp [SmoothBundleForm.eval₂_apply]
  have hclosed : ν.leftInvariantForm.IsClosed := by
    apply (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr
    rw [ν.leftInvariantKirillovForm_def] at hz
    exact neg_eq_zero.mp hz
  obtain ⟨ψ,hs,hd⟩ := exists_mextDeriv_eq_of_simplyConnectedSpace (r := ⊤) le_top ν.leftInvariantForm.isSmoothForm ((SmoothForm.isClosed_def _).mp hclosed)
  let f (g : U.G) : ℝ := ψ g 0
  have hψ : ψ = RoughForm.ofFunction I₀ f := ψ.eq_ofFunction
  rw [hψ] at hs hd
  obtain ⟨g,hg⟩ := criticalPoints_nonempty (I := I₀) (isSmoothForm_ofFunction_iff.mp hs).continuous
  have hcrit := mem_criticalPoints_iff_mfderiv_eq_zero.mp hg
  ext x
  rw [← ν.leftInvariantForm_apply_mulInvariantVectorField x g,← hd,mextDeriv_ofFunction_apply,hcrit]; rfl

/-- Nonzero central directions would pair with the invariant metric to give
nonzero covectors annihilating all brackets. -/
theorem center_eq_bot : center ℝ 𝔲 = ⊥ := by
  obtain ⟨B,_,hpos,hAd⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I₀) (G := U.G)
  have hinv := lieInvariant_of_isInvariantForm hAd
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := I₀) (n := ∞) (by simp) (1 : U.G))
  apply eq_bot_iff.mpr
  intro z hz
  have hzero := bracket_annihilator_zero U ((B z).comp e.symm.toLinearMap) (fun x y => by
    change B z (e.symm ⁅x,y⁆) = 0
    have h := hinv (e.symm x) z (e.symm y)
    rw [show ⁅e.symm x,z⁆ = 0 from hz _,map_zero,LinearMap.zero_apply] at h
    rw [LieEquiv.map_lie]; exact neg_eq_zero.mp h.symm)
  have hn := LinearMap.congr_fun hzero (e z)
  change B z (e.symm (e z)) = 0 at hn
  rw [e.symm_apply_apply] at hn
  by_contra ne
  exact (hpos z ne).ne' hn

theorem killing_self_neg {x : 𝔲} (hx : x ≠ 0) : killingForm ℝ 𝔲 x x < 0 := by
  refine lt_of_le_of_ne x.killingForm_self_nonpos fun h => hx ?_
  have hc := x.killingForm_self_eq_zero_iff.mp h
  rwa [center_eq_bot U] at hc

theorem isKilling : IsKilling ℝ 𝔲 := by
  constructor
  apply eq_bot_iff.mpr
  intro x hx
  by_contra ne
  exact (killing_self_neg U ne).ne (((⊤ : LieIdeal ℝ 𝔲).mem_killingCompl ℝ 𝔲).mp hx x (by simp))

theorem isSemisimple : IsSemisimple ℝ 𝔲 := by
  let := isKilling U
  let : FiniteDimensional ℝ 𝔲 := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  infer_instance

end CartanDetection.CompactLie
