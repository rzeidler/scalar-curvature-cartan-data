module
public import CartanDetection.Lib.CoverDifferential
public import CartanDetection.Lib.SpinCover
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup

/-! Abstract unitary representations and the full coefficient Casimir. -/
@[expose] public section
noncomputable section
open Manifold
open scoped Manifold ContDiff ComplexOrder Bundle TensorProduct
namespace CartanDetection

/-- Bundle the space so that its type can vary with the representation; no basis is data. -/
structure HermitianSpace where
  V : Type
  [norm : NormedAddCommGroup V]
  [ips : InnerProductSpace ℂ V]
  [fd : FiniteDimensional ℂ V]

attribute [instance] HermitianSpace.norm HermitianSpace.ips HermitianSpace.fd

abbrev HermitianSpace.Op (A : HermitianSpace) := A.V →L[ℂ] A.V

structure UnitaryRep (H : CompactLie) extends HermitianSpace where
  act : H.G →* (V →L[ℂ] V)
  unitary (h) (v w : V) : inner ℂ (act h v) (act h w) = inner ℂ v w
  smooth : ContMDiff (model H.E) 𝓘(ℝ, V →L[ℂ] V) ∞ act

structure CartanDatum {X : SymmetricSpace} (P : Presentation X) where
  even : UnitaryRep (spinCover P).H
  odd : UnitaryRep (spinCover P).H
  evenSign : even.act (spinCover P).z = -1
  oddSign : odd.act (spinCover P).z = -1
  count : ℕ
  V : Fin count → UnitaryRep P.group
  nonzero (j) : Nontrivial (V j).V

namespace HermitianSpace

abbrev orthSum (A B : HermitianSpace) : HermitianSpace := { V := WithLp 2 (A.V × B.V) }
abbrev tensor (A B : HermitianSpace) : HermitianSpace := { V := A.V ⊗[ℂ] B.V }

/-- Block-diagonal action on the orthogonal sum. -/
def sumOp {A B : HermitianSpace} (a : A.Op) (b : B.Op) : (A.orthSum B).Op :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ A.V B.V
  e.symm.toContinuousLinearMap ∘L (a.prodMap b) ∘L e.toContinuousLinearMap

end HermitianSpace

/-- Right-associated tensor of the ordered factors. The empty tensor is the scalar line. -/
def tensorSpace {H : CompactLie} : List (UnitaryRep H) → HermitianSpace
  | [] => { V := ℂ }
  | r :: rs => r.toHermitianSpace.tensor (tensorSpace rs)

def tensorAction {H : CompactLie} (g : H.G) : (rs : List (UnitaryRep H)) → (tensorSpace rs).Op
  | [] => 1
  | r :: rs => TensorProduct.mapL (r.act g) (tensorAction g rs)

variable {X : SymmetricSpace} {P : Presentation X}

/-- (W⁰ ⊕ W¹) ⊗ ⨂ⱼ Vⱼ with its tensor product Hermitian metric. -/
abbrev fullSpace (D : CartanDatum P) : HermitianSpace :=
  (D.even.toHermitianSpace.orthSum D.odd.toHermitianSpace).tensor (tensorSpace (List.ofFn D.V))

def fullAction (D : CartanDatum P) (h : (spinCover P).H.G) : (fullSpace D).Op :=
  TensorProduct.mapL (HermitianSpace.sumOp (A := D.even.toHermitianSpace)
    (B := D.odd.toHermitianSpace) (D.even.act h) (D.odd.act h))
    (tensorAction ((spinCover P).q h) (List.ofFn D.V))

/-- Auxiliary orthonormal basis for contraction in the cover Lie algebra, using dq and P.B. -/
def metricBasis (P : Presentation X) :
    {b : Module.Basis (Fin (spinCover P).H.dim) ℝ (spinCover P).H.E // ∀ i j,
      let dq := mfderiv (model (spinCover P).H.E) (model P.group.E) (spinCover P).q 1
      P.B (dq (b i)) (dq (b j)) = if i = j then 1 else 0} := by
  let C := spinCover P
  let dq := mfderiv (model C.H.E) (model P.group.E) C.q 1
  have hinj : Function.Injective dq :=
    injective_mfderiv_one C.q C.smooth (U := {C.z}ᶜ) isClosed_singleton.isOpen_compl
      C.nontrivial.symm fun x hx h => ((C.kernel x).1 h).resolve_right hx
  let B : LinearMap.BilinForm ℝ C.H.E := P.B.comp dq.toLinearMap dq.toLinearMap
  have hsym : LinearMap.IsSymm B := ⟨fun x y => P.symmB _ _⟩
  -- Choose an orthogonal basis for the pullback form, then normalize each vector.
  let b := (LinearMap.BilinForm.exists_orthogonal_basis hsym).choose
  have hb : B.IsOrthoᵢ b := (LinearMap.BilinForm.exists_orthogonal_basis hsym).choose_spec
  have hpos i : 0 < B (b i) (b i) :=
    P.posB _ (fun h => b.ne_zero i (hinj (h.trans dq.map_zero.symm)))
  let c i : ℝˣ := Units.mk0 (Real.sqrt (B (b i) (b i)))⁻¹
    (inv_ne_zero (Real.sqrt_pos.2 (hpos i)).ne')
  refine ⟨b.unitsSMul c, fun i j => ?_⟩
  change B ((b.unitsSMul c) i) ((b.unitsSMul c) j) = _
  simp only [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte, c, Units.val_mk0]
    rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (hpos i).le,
      inv_mul_cancel₀ (hpos i).ne']
  · simp [h, hb h]

/-- Real differential of the action with values in complex endomorphisms. -/
def infinitesimal (D : CartanDatum P) : (spinCover P).H.E →L[ℝ] (fullSpace D).Op :=
  mfderiv (model (spinCover P).H.E) (model (fullSpace D).Op) (fullAction D) 1

def metricCasimir (D : CartanDatum P) : (fullSpace D).Op :=
  -∑ i, (infinitesimal D ((metricBasis P).val i)) ^ 2

/-- The matrix of the intrinsic Casimir is the negative sum of the squared generator matrices.
No orthonormality of the *coefficient* basis is needed for this algebraic identity. -/
theorem metricCasimir_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (D : CartanDatum P)
    (b : Module.Basis ι ℂ (fullSpace D).V) :
    (metricCasimir D).toLinearMap.toMatrix b b =
      -∑ i, ((infinitesimal D ((metricBasis P).val i)).toLinearMap.toMatrix b b) ^ 2 := by
  let coord : (fullSpace D).Op →+* Matrix ι ι ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp ContinuousLinearMap.toLinearMapRingHom
  change coord (-∑ i, (infinitesimal D ((metricBasis P).val i)) ^ 2) =
    -∑ i, (coord (infinitesimal D ((metricBasis P).val i))) ^ 2
  simp only [map_neg, map_sum, map_pow]

/-- TauCeti's scalar curvature of the given metric's Levi-Civita connection. -/
def scalarCurvature (X : SymmetricSpace) (x : X.M) : ℝ := by
  letI : IsContMDiffRiemannianBundle (model X.E) 1 X.E
      (fun x : X.M => TangentSpace (model X.E) x) := X.smoothMetric.of_le (by simp)
  exact (CovariantDerivative.leviCivitaConnection (model X.E) X.M).scalarCurvature x

def casimirDifference (D : CartanDatum P) : (fullSpace D).Op :=
  ((scalarCurvature X (P.proj 1) / 8 : ℝ) : ℂ) • 1 - metricCasimir D

/-- Hermitian operator order; no choice of coefficient coordinates. -/
def ScalarDetecting (D : CartanDatum P) : Prop := (casimirDifference D).IsPositive

/-- For computations one may choose *any* orthonormal coefficient basis. -/
theorem scalarDetecting_iff_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (D : CartanDatum P)
    (b : OrthonormalBasis ι ℂ (fullSpace D).V) : ScalarDetecting D ↔
    ((casimirDifference D).toLinearMap.toMatrix b.toBasis b.toBasis).PosSemidef := by
  rw [LinearMap.posSemidef_toMatrix_iff, ContinuousLinearMap.isPositive_toLinearMap_iff]
  rfl

end CartanDetection
