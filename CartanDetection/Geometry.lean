module
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Geometric domain of the conditional Cartan-detection theorem. All manifolds are real,
finite dimensional, and modelled without boundary. A presentation carries a metric on the
whole Lie algebra, not just the quotient metric. -/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff Bundle Topology
open Manifold Filter Bundle
namespace CartanDetection

abbrev model (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

structure SymmetricSpace where
  E : Type
  [modelNorm : NormedAddCommGroup E]
  [modelSpace : NormedSpace ℝ E]
  [modelFinite : FiniteDimensional ℝ E]
  M : Type
  [metric : MetricSpace M]
  [charts : ChartedSpace E M]
  [smooth : IsManifold (model E) ∞ M]
  [riemann : RiemannianBundle (fun x : M => TangentSpace (model E) x)]
  [smoothMetric : IsContMDiffRiemannianBundle (model E) ∞ E
    (fun x : M => TangentSpace (model E) x)]
  [lengthMetric : IsRiemannianManifold (model E) M]
  [compact : CompactSpace M]
  [simplyConnected : SimplyConnectedSpace M]
  inhabited : Nonempty M
  /-- Global point symmetries (the differential at the fixed point is minus identity). -/
  symmetry (x : M) : ∃ s : M ≃ᵢ M, ContMDiff (model E) (model E) ∞ s ∧
    s x = x ∧ Function.Involutive s ∧ ∀ v, mfderiv (model E) (model E) s x v = -v

attribute [instance] SymmetricSpace.modelNorm SymmetricSpace.modelSpace SymmetricSpace.modelFinite
attribute [instance] SymmetricSpace.metric SymmetricSpace.charts SymmetricSpace.smooth
  SymmetricSpace.riemann SymmetricSpace.smoothMetric SymmetricSpace.lengthMetric
  SymmetricSpace.compact SymmetricSpace.simplyConnected

structure CompactLie where
  E : Type
  [modelNorm : NormedAddCommGroup E]
  [modelSpace : NormedSpace ℝ E]
  [modelFinite : FiniteDimensional ℝ E]
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [hausdorff : T2Space G]
  [compact : CompactSpace G]
  [charts : ChartedSpace E G]
  [smooth : IsManifold (model E) ∞ G]
  [lie : LieGroup (model E) ∞ G]

attribute [instance] CompactLie.modelNorm CompactLie.modelSpace CompactLie.modelFinite
attribute [instance] CompactLie.group CompactLie.top CompactLie.hausdorff CompactLie.compact
  CompactLie.charts CompactLie.smooth CompactLie.lie

instance (H : CompactLie) : IsTopologicalGroup H.G :=
  topologicalGroup_of_lieGroup (model H.E) ∞

/-- Dimensions used for cohomological degrees, not extra structure. -/
abbrev SymmetricSpace.dim (X : SymmetricSpace) := Module.finrank ℝ X.E
abbrev CompactLie.dim (H : CompactLie) := Module.finrank ℝ H.E

structure Presentation (X : SymmetricSpace) where
  group : CompactLie
  [simplyConnected : SimplyConnectedSpace group.G]
  sigma : group.G ≃* group.G
  invol : Function.Involutive sigma
  sigmaSmooth : ContMDiff (model group.E) (model group.E) ∞ sigma
  proj : group.G → X.M
  projSmooth : ContMDiff (model group.E) (model X.E) ∞ proj
  onto : Function.Surjective proj
  /-- Fibres are precisely left cosets of the fixed subgroup. -/
  fiber (g h : group.G) : proj g = proj h ↔ sigma (g⁻¹ * h) = g⁻¹ * h
  /-- Inner product on the tangent space at the identity. -/
  B : LinearMap.BilinForm ℝ (TangentSpace (model group.E) (1 : group.G))
  symmB (v w) : B v w = B w v
  posB (v) : v ≠ 0 → 0 < B v v
  adInvariant (g : group.G) (v w) :
    let A := mfderiv (model group.E) (model group.E) (fun h => g * h * g⁻¹) 1
    B (A v) (A w) = B v w
  sigmaInvariant (v w) :
    let S := mfderiv (model group.E) (model group.E) sigma 1
    B (S v) (S w) = B v w
  /-- The quotient map identifies the horizontal metric with the given metric everywhere,
  using left translation to express tangent vectors in identity coordinates. -/
  horizontalIsometry (g : group.G) :
    let D := mfderiv (model group.E) (model X.E) (fun h => proj (g * h)) 1
    Function.Surjective D ∧ ∀ v w, (∀ u, D u = 0 → B v u = 0) →
      (∀ u, D u = 0 → B w u = 0) → B v w = inner ℝ (D v) (D w)

/-- Existence of the compatible simply connected presentation (not part of the input). -/
theorem presentation_exists (X : SymmetricSpace) : Nonempty (Presentation X) := by sorry

end CartanDetection
