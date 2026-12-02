module
public import CartanDetection.Lib.InvariantForms
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
public import CartanDetection.CharacterClasses

/-! The Maurer–Cartan equation: for a left-invariant one-form `α = L ∘ θ` on a compact Lie
group, `dα(v, w) = -L([θ v, θ w])`. With the convention
`dα(X, Y) = X α(Y) - Y α(X) - α([X, Y])` the constant is `-1`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

section MaurerCartan
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The left-invariant one-form `L ∘ θ`, as a smooth form. -/
def leftOneForm (H : CompactLie) (L : H.E →L[ℝ] F) : SmoothForm (model H.E) H.G F 1 :=
  ⟨leftInvariantForm H (ContinuousAlternatingMap.ofSubsingleton ℝ H.E F (0 : Fin 1) L),
    (leftInvariantForm_smooth _ _).mem_smoothBundleForms⟩

theorem leftOneForm_apply (H : CompactLie) (L : H.E →L[ℝ] F) (g : H.G)
    (v : Fin 1 → TangentSpace (model H.E) g) :
    (leftOneForm H L).1 g v =
      L (mfderiv (model H.E) (model H.E) (fun h : H.G => g⁻¹ * h) g (v 0)) := rfl

/-- A left-invariant one-form is constant on left-invariant vector fields. -/
theorem leftOneForm_mulInvariantVectorField (H : CompactLie) (L : H.E →L[ℝ] F)
    (x : GroupLieAlgebra (model H.E) H.G) (g : H.G) :
    (leftOneForm H L).1 g ![mulInvariantVectorField x g] = L x :=
  congrArg L (mfderiv_inv_mul_mulInvariantVectorField (I := model H.E) x g)

set_option maxHeartbeats 1000000 in
/-- The Maurer–Cartan equation on left-invariant vector fields. -/
theorem mextDeriv_leftOneForm_invariant (H : CompactLie) (L : H.E →L[ℝ] F)
    (x y : GroupLieAlgebra (model H.E) H.G) (g : H.G) :
    mextDeriv (leftOneForm H L).1 g
        ![mulInvariantVectorField x g, mulInvariantVectorField y g] =
      -L (groupBracket H x y) := by
  have h := SmoothForm.mextDeriv_apply_one (φ := leftOneForm H L) (x := g)
    (V := mulInvariantVectorField x) (W := mulInvariantVectorField y)
    (mdifferentiableAt_mulInvariantVectorField x) (mdifferentiableAt_mulInvariantVectorField y)
  have hc (z : GroupLieAlgebra (model H.E) H.G) :
      (fun k : H.G => (leftOneForm H L).1 k ![mulInvariantVectorField z k]) = fun _ => L z :=
    funext fun k => leftOneForm_mulInvariantVectorField H L z k
  have hb : (leftOneForm H L).1 g ![VectorField.mlieBracket (model H.E)
      (mulInvariantVectorField x) (mulInvariantVectorField y) g] = L (groupBracket H x y) := by
    rw [← mulInvariantVector_mlieBracket x y]
    exact leftOneForm_mulInvariantVectorField H L _ g
  rw [hc x, hc y, hb, mvfderiv_const, mvfderiv_const] at h
  refine h.trans ?_
  change (0 : F) - 0 - L (groupBracket H x y) = -L (groupBracket H x y)
  rw [sub_zero, zero_sub]

/-- **Maurer–Cartan equation.** For the left-invariant one-form `α = L ∘ θ` and tangent vectors
`v, w` at `g`, `dα(v, w) = -L([θ v, θ w])`. -/
theorem mextDeriv_leftInvariantForm (H : CompactLie) (L : H.E →L[ℝ] F) (g : H.G)
    (v w : TangentSpace (model H.E) g) :
    mextDeriv (leftInvariantForm H
        (ContinuousAlternatingMap.ofSubsingleton ℝ H.E F (0 : Fin 1) L)) g ![v, w] =
      -L (groupBracket H
        (mfderiv (model H.E) (model H.E) (fun h : H.G => g⁻¹ * h) g v)
        (mfderiv (model H.E) (model H.E) (fun h : H.G => g⁻¹ * h) g w)) := by
  have h := mextDeriv_leftOneForm_invariant H L
    (mfderiv (model H.E) (model H.E) (fun h : H.G => g⁻¹ * h) g v)
    (mfderiv (model H.E) (model H.E) (fun h : H.G => g⁻¹ * h) g w) g
  rw [mulInvariantVectorField_mfderiv_inv_mul (I := model H.E) v,
    mulInvariantVectorField_mfderiv_inv_mul (I := model H.E) w] at h
  exact h

/-- The Maurer–Cartan equation for the bundled exterior derivative, on an arbitrary pair of
tangent vectors. -/
theorem mextDerivₗ_leftOneForm_apply (H : CompactLie) (L : H.E →L[ℝ] F) (g : H.G)
    (v : Fin 2 → TangentSpace (model H.E) g) :
    (mextDerivₗ (model H.E) 1 (leftOneForm H L)).1 g v =
      -L (groupBracket H
        (mfderiv (model H.E) (model H.E) (fun h : H.G => g⁻¹ * h) g (v 0))
        (mfderiv (model H.E) (model H.E) (fun h : H.G => g⁻¹ * h) g (v 1))) := by
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  have h := mextDeriv_leftInvariantForm H L g (v 0) (v 1)
  rw [← hv] at h
  exact (congrArg (fun φ : RoughForm (model H.E) H.G F 2 => φ g v)
    (mextDerivₗ_apply (model H.E) 1 (leftOneForm H L))).trans h

end MaurerCartan

end CartanDetection
