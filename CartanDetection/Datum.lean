module
public import CartanDetection.Geometry
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

/-! Based finite dimensional unitary representations and the full coefficient Casimir. -/
@[expose] public section
noncomputable section
open Manifold
open scoped Manifold ContDiff ComplexOrder Bundle
namespace CartanDetection

/-- A spin isotropy cover, with the map to the ambient group and the nontrivial kernel element. -/
structure CoverData {X : SymmetricSpace} (P : Presentation X) where
  H : CompactLie
  q : H.G →* P.group.G
  smooth : ContMDiff (model H.dim) (model P.group.dim) ∞ q
  image (g : P.group.G) : (∃ h, q h = g) ↔ P.sigma g = g
  z : H.G
  nontrivial : z ≠ 1
  kernel (h : H.G) : q h = 1 ↔ h = 1 ∨ h = z

/-- TODO: construct specifically the isotropy pullback of Spin → SO (not an arbitrary cover). -/
def spinCover {X : SymmetricSpace} (P : Presentation X) : CoverData P := by sorry

structure UnitaryRep (H : CompactLie) where
  dim : ℕ
  act : H.G →* Matrix (Fin dim) (Fin dim) ℂ
  unitary (h) : (act h).conjTranspose * act h = 1
  smooth (i j : Fin dim) : ContMDiff (model H.dim) 𝓘(ℝ, ℂ) ∞ (fun h => act h i j)

structure CartanDatum {X : SymmetricSpace} (P : Presentation X) where
  even : UnitaryRep (spinCover P).H
  odd : UnitaryRep (spinCover P).H
  evenSign : even.act (spinCover P).z = -1
  oddSign : odd.act (spinCover P).z = -1
  count : ℕ
  V : Fin count → UnitaryRep P.group
  nonzero (j) : 0 < (V j).dim

variable {X : SymmetricSpace} {P : Presentation X}

/-- Index set of the tensor product basis of (W⁰ ⊕ W¹) ⊗ ⨂ⱼ Vⱼ. -/
abbrev FullIndex (D : CartanDatum P) :=
  (Fin D.even.dim ⊕ Fin D.odd.dim) × ((j : Fin D.count) → Fin (D.V j).dim)

/-- Coefficient of the full action, including restriction of each group factor via `q`. -/
def fullAction (D : CartanDatum P) (h : (spinCover P).H.G) :
    Matrix (FullIndex D) (FullIndex D) ℂ := fun i k =>
  Matrix.fromBlocks (D.even.act h) 0 0 (D.odd.act h) i.1 k.1 *
    ∏ j, (D.V j).act ((spinCover P).q h) (i.2 j) (k.2 j)

/-- Choose a Lie algebra basis orthonormal for the metric pulled back through dq. -/
def metricBasis (P : Presentation X) :
    {b : Module.Basis (Fin (spinCover P).H.dim) ℝ (Euc (spinCover P).H.dim) // ∀ i j,
      let dq := mfderiv (model (spinCover P).H.dim) (model P.group.dim) (spinCover P).q 1
      P.B (dq (b i)) (dq (b j)) = if i = j then 1 else 0} := by sorry

/-- Differentiate the full action entrywise along the chosen metric basis. -/
def infinitesimal (D : CartanDatum P) (a : Fin (spinCover P).H.dim) :
    Matrix (FullIndex D) (FullIndex D) ℂ := fun i k =>
  mfderiv (model (spinCover P).H.dim) 𝓘(ℝ, ℂ) (fun h => fullAction D h i k) 1
    ((metricBasis P).val a)

def metricCasimir (D : CartanDatum P) : Matrix (FullIndex D) (FullIndex D) ℂ :=
  -∑ a, infinitesimal D a * infinitesimal D a

/-- TauCeti's scalar curvature of the given metric's Levi-Civita connection. -/
def scalarCurvature (X : SymmetricSpace) (x : X.M) : ℝ := by
  letI : IsContMDiffRiemannianBundle (model X.dim) 1 (Euc X.dim)
      (fun x : X.M => TangentSpace (model X.dim) x) := X.smoothMetric.of_le (by simp)
  exact (CovariantDerivative.leviCivitaConnection (model X.dim) X.M).scalarCurvature x

/-- Hermitian operator order, expressed by positive semidefiniteness of the difference. -/
def ScalarDetecting (D : CartanDatum P) : Prop :=
  (((scalarCurvature X (P.proj 1) / 8 : ℝ) : ℂ) • (1 : Matrix (FullIndex D) _ ℂ) -
    metricCasimir D).PosSemidef

end CartanDetection
