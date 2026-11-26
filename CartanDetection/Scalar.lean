module
public import CartanDetection.Construction
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! Proposition 3.16 via the weight hull of the isotropy spin module Σ_p. -/
@[expose] public section
noncomputable section
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

/-- Infinitesimal weights live in the real dual of Lie(T_K). -/
abbrev Weight := Module.Dual ℝ (torusLie P)

/-- Raise a covector using the restricted presentation metric, not an auxiliary chart norm. -/
def weightSharp : Weight P ≃ₗ[ℝ] torusLie P :=
  ((P.B.restrict (torusLie P)).toDual (by
    constructor <;> intro v hv <;> by_contra h
    all_goals
      have hn : (v : P.group.E) ≠ 0 := fun hz => h (Subtype.ext hz)
      exact (P.posB _ hn).ne' (hv v))).symm
/-- Infinitesimal weights of the full action, using the torus in the chosen construction. -/
def fullWeights (D : CartanDatum P) : Set (Weight P) :=
  {μ | ∃ v : (fullSpace D).V, v ≠ 0 ∧ ∀ (u : torusLie P) (w : (spinCover P).H.E),
    mfderiv (model (spinCover P).H.E) (model P.group.E) (spinCover P).q 1 w = (u : P.group.E) →
      infinitesimal D w v = (Complex.I * (μ u : ℂ)) • v}
/-- On 𝔭 the torus acts in orthogonal rotation planes and fixed directions. The
full spin weights are all signed half-sums of the plane speeds; fixed directions
only affect multiplicity. Using a basis of the *whole* eigenspace keeps repeated
planes and excludes proper subrepresentations. -/
def spinWeights : Set (Weight P) :=
  {μ | ∃ (r k : ℕ) (θ : Fin r → Weight P)
      (b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))),
      (∀ i j, P.B (b i : P.group.E) (b j : P.group.E) = if i = j then 1 else 0) ∧
      (∀ i, IsRotationPair (θ i) (b (.inl (i, false))) (b (.inl (i, true)))) ∧
      (∀ (u : torusLie P) j, groupBracket P.group u (b (.inr j)) = 0) ∧
      ∃ ε : Fin r → Bool, μ = (2 : ℝ)⁻¹ • ∑ i, if ε i then θ i else -θ i}

/-- Half-sum over distinct positive roots of 𝔨, not over roots of 𝔤. -/
def weylVector : Weight P :=
  let positive := {α ∈ adjointRoots P.group (isotropyTorus P) (sigmaEigenspace P 1) |
    0 < α (chamberPoint P)}
  have hfin : positive.Finite :=
    (adjointRoots_finite ..).subset fun _ h => h.1
  (2 : ℝ)⁻¹ • ∑ α ∈ hfin.toFinset, α

def casimirValue (μ : Weight P) : ℝ := (μ + (2 : ℝ) • weylVector P) (weightSharp P μ)

/-- Lemma 3.17. -/
theorem coefficient_weight_hull :
    fullWeights P (construction P).datum ⊆ convexHull ℝ (spinWeights P) := by sorry

/-- The sublevel sets of the Casimir polynomial are convex: the Jensen gap
is a nonnegative multiple of the squared distance in the dual metric. -/
theorem convex_casimir_sublevel (c : ℝ) : Convex ℝ {μ | casimirValue P μ ≤ c} := by
  have pos (δ : Weight P) : 0 ≤ δ (weightSharp P δ) := by
    by_cases hz : δ = 0
    · simp [hz]
    · have hne := (weightSharp P).map_ne_zero_iff.mpr hz
      have h := congrArg (fun l : Weight P => l (weightSharp P δ))
        ((weightSharp P).symm_apply_apply δ)
      rw [← h]
      exact (P.posB _ fun h0 => hne (Subtype.ext h0)).le
  intro μ hμ ν hν a b ha hb hab
  change casimirValue P μ ≤ c at hμ
  change casimirValue P ν ≤ c at hν
  change casimirValue P (a • μ + b • ν) ≤ c
  have hgap := mul_nonneg (mul_nonneg ha hb) (pos (μ - ν))
  calc
    _ ≤ a * casimirValue P μ + b * casimirValue P ν := by
      obtain rfl : b = 1 - a := by linarith
      simp only [casimirValue, map_add, map_sub, map_smul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hgap ⊢
      linarith only [hgap]
    _ ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hμ ha)
      (mul_le_mul_of_nonneg_left hν hb)
    _ = c := by rw [← add_mul, hab, one_mul]

/-- The representation-theoretic part of Lemma 3.18, before taking convex combinations. -/
theorem spin_weight_bound_on_weights {μ : Weight P} (h : μ ∈ spinWeights P) :
    casimirValue P μ ≤ scalarCurvature X (P.proj 1) / 8 := by sorry

/-- Lemma 3.18. -/
theorem spin_weight_bound {μ : Weight P} (h : μ ∈ convexHull ℝ (spinWeights P)) :
    casimirValue P μ ≤ scalarCurvature X (P.proj 1) / 8 :=
  convexHull_min (fun _ hμ => spin_weight_bound_on_weights P hμ) (convex_casimir_sublevel P _) h

/-- The metric highest-weight formula on irreducible summands and orthogonal decomposition.
A bound for all weights in particular bounds the highest weights. -/
theorem scalarDetecting_of_weight_bound (D : CartanDatum P)
    (h : ∀ μ ∈ fullWeights P D, casimirValue P μ ≤ scalarCurvature X (P.proj 1) / 8) :
    ScalarDetecting D := by sorry

theorem constructed_scalarDetecting : ScalarDetecting (construction P).datum :=
  scalarDetecting_of_weight_bound P _ fun _ h => spin_weight_bound P (coefficient_weight_hull P h)

end CartanDetection
