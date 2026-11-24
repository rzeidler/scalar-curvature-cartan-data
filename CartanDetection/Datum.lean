module
public import CartanDetection.Geometry
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

/-! Abstract unitary representations and the full coefficient Casimir. -/
@[expose] public section
noncomputable section
open Manifold
open scoped Manifold ContDiff ComplexOrder Bundle TensorProduct
namespace CartanDetection

/-- A spin isotropy cover, with the map to the ambient group and the nontrivial kernel element. -/
structure CoverData {X : SymmetricSpace} (P : Presentation X) where
  H : CompactLie
  q : H.G →* P.group.G
  smooth : ContMDiff (model H.E) (model P.group.E) ∞ q
  image (g : P.group.G) : (∃ h, q h = g) ↔ P.sigma g = g
  z : H.G
  nontrivial : z ≠ 1
  kernel (h : H.G) : q h = 1 ↔ h = 1 ∨ h = z

/-- TODO: construct specifically the isotropy pullback of Spin → SO (not an arbitrary cover). -/
def spinCover {X : SymmetricSpace} (P : Presentation X) : CoverData P := by sorry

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
      P.B (dq (b i)) (dq (b j)) = if i = j then 1 else 0} := by sorry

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
