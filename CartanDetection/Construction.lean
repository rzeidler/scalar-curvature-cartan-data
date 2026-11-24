module
public import CartanDetection.Cohomology

@[expose] public section
noncomputable section
namespace CartanDetection

open Manifold
open scoped Manifold ContDiff

/-- Tangent velocities at the identity of smooth curves in a subgroup of G. -/
def subgroupLie (G : CompactLie) (T : Subgroup G.G) : Submodule ℝ G.E :=
  Submodule.span ℝ {v | ∃ γ : ℝ → G.G, γ 0 = 1 ∧ (∀ t, γ t ∈ T) ∧
    ContMDiff (model ℝ) (model G.E) ∞ γ ∧ mfderiv (model ℝ) (model G.E) γ 0 1 = v}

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
  [torusCompact : CompactSpace TK]
  [torusCharts : ChartedSpace (subgroupLie P.group TK) TK]
  /-- The orientation used for integration along the right torus factor. -/
  torusOrientation : TauCeti.HomologicalOrientation TK (subgroupLie P.group TK)
    (Module.finrank ℝ (subgroupLie P.group TK))

/-- TODO: make the compatible root choices, use the non-representatives of involution
orbits for the V's, and split the signed coefficients of J_G / Δ_K to construct W. -/
def construction {X : SymmetricSpace} (P : Presentation X) : Construction P := by sorry

abbrev torusLie {X : SymmetricSpace} (P : Presentation X) := subgroupLie P.group (construction P).TK

end CartanDetection
