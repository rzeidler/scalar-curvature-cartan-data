module
public import CartanDetection.Lib.ExponentialGraph
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
public import TauCeti.Geometry.Lie.Exponential.Units.Basic

/-! The determinant-one intertwiner group of a Lie algebra representation.
The adjoint-exponential formula puts the paired exponentials in the graph;
finiteness of the determinant-one commutant makes its projection a covering. -/
@[expose] public section
noncomputable section
namespace CartanDetection.ExponentialGraph
open Manifold TauCeti TauCeti.Lie NormedSpace
open scoped Manifold ContDiff Topology

/-- Exponentiation commutes with an intertwiner, even between different spaces. -/
theorem intertwine_exp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] E) (B : F →L[ℝ] F) (f : E →L[ℝ] F) (hi : ∀ v, f (A v) = B (f v)) (v : E) :
    f (exp A v) = exp B (f v) := by
  have hp (n : ℕ) (x : E) : f ((A ^ n) x) = (B ^ n) (f x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,hi,ih]
  have h := ((exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL (ContinuousLinearMap.apply ℝ E v)).mapL f
  have k := (exp_series_hasSum_exp' (𝕂 := ℝ) B).mapL (ContinuousLinearMap.apply ℝ F (f v))
  simp only [ContinuousLinearMap.apply_apply,map_smul,hp] at h k
  exact h.unique k

attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal
variable (U : CompactLie) {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
local notation "𝔲" => LeftInvariantDerivation (model U.E) U.G
variable (d : LeftInvariantDerivation (model U.E) U.G →ₗ⁅ℝ⁆ R) (D : Subgroup Rˣ)

/-- A group element and a unit inducing the same automorphism of the image
of the Lie algebra, with the unit restricted to the subgroup `D`. -/
def graphs : Subgroup (U.G × Rˣ) where
  carrier := {p | p.2 ∈ D ∧ ∀ x, d (Ad (I := model U.E) p.1 x) = (p.2 : R) * d x * ↑p.2⁻¹}
  one_mem' := ⟨D.one_mem,fun x => by simp⟩
  mul_mem' := by
    rintro ⟨g,u⟩ ⟨h,v⟩ ⟨hu,hg⟩ ⟨hv,hh⟩
    exact ⟨D.mul_mem hu hv,fun x => by simp [Ad_mul,hg,hh,mul_assoc]⟩
  inv_mem' := by
    rintro ⟨g,u⟩ ⟨hu,hg⟩
    refine ⟨D.inv_mem hu,fun x => ?_⟩
    have he := hg ((Ad (I := model U.E) g).symm x)
    simp only [LieEquiv.apply_symm_apply] at he
    simp [Ad_inv, he, mul_assoc]

/-- The vertical fibre embeds in the commutant inside the prescribed subgroup. -/
theorem kernel_discrete (hk : {u : Rˣ | u ∈ D ∧ ∀ x, Commute (u : R) (d x)}.Finite) :
    IsDiscrete ((proj U (graphs U d D)).ker : Set (graphs U d D)) := by
  let S := graphs U d D
  let Q := (proj U S).ker
  let V := {u : Rˣ | u ∈ D ∧ ∀ x, Commute (u : R) (d x)}
  let k (a : Q) : V := ⟨a.val.val.2,a.val.prop.1,fun x => by
    have h := a.val.prop.2 x
    have h1 : a.val.val.1 = 1 := a.prop
    rw [h1,Ad_one,LieEquiv.refl_apply] at h
    exact (show d x * (a.val.val.2 : R) = (a.val.val.2 : R) * d x from by
      conv_lhs => rw [h]; simp [mul_assoc]).symm⟩
  have : Finite V := hk.to_subtype
  have : Finite Q := Finite.of_injective k fun a b e => Subtype.ext (Subtype.ext (Prod.ext
    ((show a.val.val.1 = 1 from a.prop).trans (show b.val.val.1 = 1 from b.prop).symm)
    (congrArg Subtype.val e)))
  exact (Set.toFinite (Q : Set S)).isDiscrete

include U in
theorem exponential_mem (hD : ∀ x, expUnit (d x) ∈ D) (x : 𝔲) : (lieExp x,expUnit (d x)) ∈ graphs U d D := by
  let : FiniteDimensional ℝ 𝔲 := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  refine ⟨hD x,fun y => ?_⟩
  change d (Ad (I := model U.E) (lieExp x) y) = _
  rw [x.Ad_lieExp_apply,← expUnit_neg,expUnit_coe,expUnit_coe,← exp_continuousCommutator_apply]
  exact intertwine_exp _ _ d.toLinearMap.toContinuousLinearMap (fun t => by
    rw [continuousCommutator_apply]; exact d.map_lie x t) y

/-- The integrated action agrees on all exponentials; in particular every
exponential period acts as the identity. -/
theorem integrate_operator [SimplyConnectedSpace U.G] (hD : ∀ x, expUnit (d x) ∈ D)
    (hk : {u : Rˣ | u ∈ D ∧ ∀ x, Commute (u : R) (d x)}.Finite) :
    ∃ ρ : U.G →* Rˣ, Continuous ρ ∧ ∀ x : 𝔲, ρ (lieExp x) = expUnit (d x) := by
  let : FiniteDimensional ℝ 𝔲 := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  exact integrate U _ _ (continuous_expUnit.comp d.toLinearMap.continuous_of_finiteDimensional)
    (by rw [map_zero,expUnit_zero]) (exponential_mem U d D hD) (kernel_discrete U d D hk)

end CartanDetection.ExponentialGraph
