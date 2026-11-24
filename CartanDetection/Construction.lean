module
public import CartanDetection.Cohomology

@[expose] public section
noncomputable section
namespace CartanDetection

/-- Data chosen together in §3.2 and Definition 3.6. The odd factors of the datum are an
ordered subfamily of the very representations appearing in the orientation hypothesis. -/
structure Construction {X : SymmetricSpace} (P : Presentation X) where
  reps : List (UnitaryRep P.group)
  fundamental : IsOrderedFundamental P.group reps
  datum : CartanDatum P
  orbitComplement : Fin datum.count ↪ Fin reps.length
  factors (j) : datum.V j = reps.get (orbitComplement j)
  /-- Image in G of the chosen maximal torus of K. -/
  TK : Subgroup P.group.G

/-- TODO: make the compatible root choices, use the non-representatives of involution
orbits for the V's, and split the signed coefficients of J_G / Δ_K to construct W. -/
def construction {X : SymmetricSpace} (P : Presentation X) : Construction P := by sorry

open Manifold
open scoped Manifold ContDiff

/-- Lie(T_K) inside Lie(G): tangent velocities at the identity of curves in the chosen torus. -/
def torusLie {X : SymmetricSpace} (P : Presentation X) : Submodule ℝ P.group.E :=
  Submodule.span ℝ {v | ∃ γ : ℝ → P.group.G, γ 0 = 1 ∧ (∀ t, γ t ∈ (construction P).TK) ∧
    ContMDiff (model ℝ) (model P.group.E) ∞ γ ∧ mfderiv (model ℝ) (model P.group.E) γ 0 1 = v}

end CartanDetection
