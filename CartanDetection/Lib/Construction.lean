module
public import CartanDetection.Lib.Cohomology
public import CartanDetection.Lib.IsotropyTorus
public import CartanDetection.Lib.FundamentalModules
public import CartanDetection.Lib.CoverLie

@[expose] public section
noncomputable section
namespace CartanDetection

open Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

/-- The orbit representatives in their original list order. The complementary
indices are precisely the odd factors of the datum. -/
def representativeIndices {n q : ℕ} (c : Fin q ↪ Fin n) : List (Fin n) := by
  classical exact (List.finRange n).filter (fun i => i ∉ Set.range c)

section Characters
variable {X : SymmetricSpace} (P : Presentation X)

/-- The positive roots of `𝔨` for the chosen chamber point. -/
def positiveRootsK : Set (Module.Dual ℝ (torusLie P)) :=
  {α ∈ adjointRoots P.group (isotropyTorus P) (sigmaEigenspace P 1) | 0 < α (chamberPoint P)}

theorem positiveRootsK_finite : (positiveRootsK P).Finite :=
  (adjointRoots_finite P.group (isotropyTorus P) (sigmaEigenspace P 1)).subset fun _ h => h.1

/-- The Weyl denominator `∏ (e^{α/2} - e^{-α/2})` of `K` as a function on `Lie(T_K)`. A root of
rotation speed `α` has character `e^{iα(u)}`, so the factor is `2i sin(α(u)/2)`. -/
def weylDenominator (u : torusLie P) : ℂ :=
  ∏ α ∈ (positiveRootsK_finite P).toFinset, 2 * Complex.I * (Real.sin (α u / 2) : ℂ)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold in
/-- The character of a representation on the Lie algebra, through the exponential map. -/
def lieCharacter {H : CompactLie} (ρ : UnitaryRep H) (u : H.E) : ℂ :=
  LinearMap.trace ℂ ρ.V (ρ.act (mulInvariantExp (I := model H.E) (G := H.G) u)).toLinearMap

/-- The derivative of the character at `u` in the direction `b`. -/
def characterDerivative {H : CompactLie} (ρ : UnitaryRep H) (b u : H.E) : ℂ :=
  deriv (fun s : ℝ => lieCharacter ρ (u + s • b)) 0

end Characters

/-- Data chosen together in §3.2 and Definition 3.6. The odd factors of the datum are an
ordered subfamily of the very representations appearing in the orientation hypothesis. -/
structure Construction {X : SymmetricSpace} (P : Presentation X) where
  reps : List (UnitaryRep P.group)
  fundamental : IsOrderedFundamental P.group reps
  datum : CartanDatum P
  orbitComplement : Fin datum.count ↪ Fin reps.length
  factors (j) : datum.V j = reps.get (orbitComplement j)
  /-- The number of involution orbits is the rank of the maximal torus of K. -/
  orbitRank : (representativeIndices orbitComplement).length = Module.finrank ℝ (torusLie P)
  /-- The involution `τ` of the fundamental representations induced by `σ`. -/
  swap : Equiv.Perm (Fin reps.length)
  swap_involutive : Function.Involutive swap
  /-- `ρ_{τ(i)} ≅ ρ_i ∘ σ`. -/
  swap_equiv (i) : ∃ e : (reps.get i).V ≃L[ℂ] (reps.get (swap i)).V,
    ∀ g v, e ((reps.get i).act (P.sigma g) v) = (reps.get (swap i)).act g (e v)
  /-- The odd factors are one representation from each two-element orbit of `τ`, and none of
  the fixed points. -/
  mem_complement (i) : i ∈ Set.range orbitComplement ↔
    swap i ∉ Set.range orbitComplement ∧ swap i ≠ i
  /-- `Δ_K · (W⁰ - W¹) = J_G` on the covering torus, as functions on its Lie algebra, where
  `J_G = det(∂_{b_l} χ_{j_k})` over the orbit representatives. The derivatives are taken along an
  arbitrary basis of `Lie(T_K)`, so the identity holds up to a nonzero constant. -/
  character_identity : ∃ c : ℂ, c ≠ 0 ∧ ∀ (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P),
    weylDenominator P ⟨coverD P w, hw⟩ * (lieCharacter datum.even w - lieCharacter datum.odd w) =
      c * (Matrix.of fun (a l : Fin (representativeIndices orbitComplement).length) =>
        characterDerivative (reps.get ((representativeIndices orbitComplement).get a))
          (Module.finBasis ℝ (torusLie P) (l.cast orbitRank) : P.group.E) (coverD P w)).det

end CartanDetection
