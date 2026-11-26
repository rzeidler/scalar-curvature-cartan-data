module
public import CartanDetection.Datum
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Algebra.Lie.OfAssociative

/-! Infinitesimal torus weights in real Lie algebra coordinates. A nonzero adjoint
weight is specified by the real and imaginary parts of a complex root vector. -/

@[expose] public section
noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace CartanDetection

/-- Tangent velocities at the identity of smooth curves in a subgroup of G. -/
def subgroupLie (G : CompactLie) (T : Subgroup G.G) : Submodule ℝ G.E :=
  Submodule.span ℝ {v | ∃ γ : ℝ → G.G, γ 0 = 1 ∧ (∀ t, γ t ∈ T) ∧
    ContMDiff (model ℝ) (model G.E) ∞ γ ∧ mfderiv (model ℝ) (model G.E) γ 0 1 = v}

abbrev TorusWeight (H : CompactLie) (T : Subgroup H.G) := Module.Dual ℝ (subgroupLie H T)

/-- The bracket on identity tangent vectors, not a bracket on the model vector space
chosen independently of the Lie group. -/
def groupBracket (H : CompactLie) (u v : H.E) : H.E :=
  @Bracket.bracket (GroupLieAlgebra (model H.E) H.G) (GroupLieAlgebra (model H.E) H.G)
    inferInstance u v

/-- The ordered pair (x,y) transforms by the infinitesimal rotation of speed α. -/
def IsRotationPair {H : CompactLie} {T : Subgroup H.G} (α : TorusWeight H T)
    (x y : H.E) : Prop :=
  ∀ u : subgroupLie H T, groupBracket H u x = α u • y ∧ groupBracket H u y = -α u • x

/-- Nonzero adjoint weights with both real components in A. For A = 𝔤 these
are the roots of G, and for A = 𝔨 and T maximal in K these are the roots of K. -/
def adjointRoots (H : CompactLie) (T : Subgroup H.G) (A : Submodule ℝ H.E) :
    Set (TorusWeight H T) :=
  {α | α ≠ 0 ∧ ∃ x ∈ A, ∃ y ∈ A, x ≠ 0 ∧ IsRotationPair α x y}

/-- In each torus basis direction, the rotation speed is an eigenvalue on
𝔤 ⊕ 𝔤. A root is determined by this finite tuple of eigenvalues. -/
theorem adjointRoots_finite (H : CompactLie) (T : Subgroup H.G) (A : Submodule ℝ H.E) :
    (adjointRoots H T A).Finite := by
  classical
  let : LieGroup (model H.E) (minSmoothness ℝ 3) H.G :=
    LieGroup.of_le (by simp [minSmoothness_of_isRCLikeNormedField] : minSmoothness ℝ 3 ≤ ∞)
  let ad (u : H.E) : Module.End ℝ H.E := LieAlgebra.ad ℝ (GroupLieAlgebra (model H.E) H.G) u
  let b := Module.finBasis ℝ (subgroupLie H T)
  let F i : Module.End ℝ (H.E × H.E) :=
    (-(ad (b i)).comp (LinearMap.snd ℝ _ _)).prod ((ad (b i)).comp (LinearMap.fst ℝ _ _))
  have ev (α : ↥(adjointRoots H T A)) i : (F i).HasEigenvalue (α.val (b i)) := by
    obtain ⟨_, x, _, y, _, hx, hxy⟩ := α.prop
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (x,y))
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => hx (congrArg Prod.fst h)⟩
    change (-groupBracket H (b i) y, groupBracket H (b i) x) = (_, _)
    simp [(hxy (b i)).1, (hxy (b i)).2]
  let coords (α : ↥(adjointRoots H T A)) (i) : (F i).Eigenvalues := ⟨_, ev α i⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective coords fun α β h =>
    Subtype.ext (b.ext fun i => congrArg Subtype.val (congrFun h i)))

/-- Oriented coroot: [x,y] spans the coroot line of the real root plane,
and α(α∨) = 2 fixes the normalization. -/
def IsCoroot {H : CompactLie} {T : Subgroup H.G} (α : TorusWeight H T)
    (h : subgroupLie H T) : Prop :=
  α h = 2 ∧ ∃ x y : H.E, IsRotationPair α x y ∧ ∃ c : ℝ, (h : H.E) = c • groupBracket H x y

def repWeights {H : CompactLie} (T : Subgroup H.G) (ρ : UnitaryRep H) :
    Set (TorusWeight H T) :=
  let dρ : H.E →L[ℝ] ρ.toHermitianSpace.Op := mfderiv (model H.E) (model ρ.toHermitianSpace.Op) ρ.act 1
  {μ | ∃ v : ρ.V, v ≠ 0 ∧ ∀ u : subgroupLie H T, dρ u v = (Complex.I * (μ u : ℂ)) • v}

/-- A fundamental list admits a single torus, regular chamber point and enumeration
of simple roots. Each entry is irreducible and its highest weight pairs with those
simple coroots as the corresponding row of the identity matrix. -/
def IsOrderedFundamental (H : CompactLie) (rs : List (UnitaryRep H)) : Prop :=
  ∃ (T : Subgroup H.G), Maximal (fun S : Subgroup H.G =>
    IsCompact (S : Set H.G) ∧ IsConnected (S : Set H.G) ∧ IsMulCommutative S) T ∧
  ∃ u₀ : subgroupLie H T,
    let roots := adjointRoots H T ⊤
    let positive := {α ∈ roots | 0 < α u₀}
    let simple := {α ∈ positive | ¬ ∃ β ∈ positive, ∃ γ ∈ positive, α = β + γ}
    (∀ α ∈ roots, α u₀ ≠ 0) ∧
    ∃ (α : Fin rs.length ≃ ↥simple) (h : Fin rs.length → subgroupLie H T),
      (∀ j, IsCoroot (α j).val (h j)) ∧ ∀ i,
        let ρ := rs.get i
        (∀ U : Submodule ℂ ρ.V, (∀ g, ∀ v ∈ U, ρ.act g v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
        ∃ μ ∈ repWeights T ρ, (∀ ν ∈ repWeights T ρ, ν u₀ ≤ μ u₀) ∧
          ∀ j, μ (h j) = if i = j then 1 else 0

end CartanDetection
