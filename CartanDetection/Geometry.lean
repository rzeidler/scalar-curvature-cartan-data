module
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Geometric domain of the conditional Cartan-detection theorem. All manifolds are real,
finite dimensional, and modelled without boundary. A presentation carries a metric on the
whole Lie algebra, not just the quotient metric. -/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff Bundle Topology
open Manifold Filter Bundle
namespace CartanDetection

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev model (n : ℕ) := 𝓘(ℝ, Euc n)

structure SymmetricSpace where
  dim : ℕ
  M : Type
  [metric : MetricSpace M]
  [charts : ChartedSpace (Euc dim) M]
  [smooth : IsManifold (model dim) ∞ M]
  [riemann : RiemannianBundle (fun x : M => TangentSpace (model dim) x)]
  [smoothMetric : IsContMDiffRiemannianBundle (model dim) ∞ (Euc dim)
    (fun x : M => TangentSpace (model dim) x)]
  [lengthMetric : IsRiemannianManifold (model dim) M]
  [compact : CompactSpace M]
  [simplyConnected : SimplyConnectedSpace M]
  inhabited : Nonempty M
  /-- Global point symmetries (the differential at the fixed point is minus identity). -/
  symmetry (x : M) : ∃ s : M ≃ᵢ M, ContMDiff (model dim) (model dim) ∞ s ∧
    s x = x ∧ Function.Involutive s ∧ ∀ v, mfderiv (model dim) (model dim) s x v = -v

attribute [instance] SymmetricSpace.metric SymmetricSpace.charts SymmetricSpace.smooth
  SymmetricSpace.riemann SymmetricSpace.smoothMetric SymmetricSpace.lengthMetric
  SymmetricSpace.compact SymmetricSpace.simplyConnected

structure CompactLie where
  dim : ℕ
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [hausdorff : T2Space G]
  [compact : CompactSpace G]
  [charts : ChartedSpace (Euc dim) G]
  [smooth : IsManifold (model dim) ∞ G]
  [lie : LieGroup (model dim) ∞ G]

attribute [instance] CompactLie.group CompactLie.top CompactLie.hausdorff CompactLie.compact
  CompactLie.charts CompactLie.smooth CompactLie.lie

structure Presentation (X : SymmetricSpace) where
  group : CompactLie
  [simplyConnected : SimplyConnectedSpace group.G]
  sigma : group.G ≃* group.G
  invol : Function.Involutive sigma
  sigmaSmooth : ContMDiff (model group.dim) (model group.dim) ∞ sigma
  proj : group.G → X.M
  projSmooth : ContMDiff (model group.dim) (model X.dim) ∞ proj
  onto : Function.Surjective proj
  /-- Fibres are precisely left cosets of the fixed subgroup. -/
  fiber (g h : group.G) : proj g = proj h ↔ sigma (g⁻¹ * h) = g⁻¹ * h
  /-- Inner product at the identity, in model-space coordinates. -/
  B : Euc group.dim →ₗ[ℝ] Euc group.dim →ₗ[ℝ] ℝ
  symmB (v w) : B v w = B w v
  posB (v) : v ≠ 0 → 0 < B v v
  adInvariant (g : group.G) (v w) :
    let A := mfderiv (model group.dim) (model group.dim) (fun h => g * h * g⁻¹) 1
    B (A v) (A w) = B v w
  sigmaInvariant (v w) :
    let S := mfderiv (model group.dim) (model group.dim) sigma 1
    B (S v) (S w) = B v w
  /-- The quotient map identifies the horizontal metric with the given metric everywhere,
  using left translation to express tangent vectors in identity coordinates. -/
  horizontalIsometry (g : group.G) :
    let D := mfderiv (model group.dim) (model X.dim) (fun h => proj (g * h)) 1
    Function.Surjective D ∧ ∀ v w, (∀ u, D u = 0 → B v u = 0) →
      (∀ u, D u = 0 → B w u = 0) → B v w = inner ℝ (D v) (D w)

/-- Existence of the compatible simply connected presentation (not part of the input). -/
theorem presentation_exists (X : SymmetricSpace) : Nonempty (Presentation X) := by sorry

end CartanDetection
