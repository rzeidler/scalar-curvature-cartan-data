module
public import CartanDetection.Cohomology
public import CartanDetection.IsotropyTorus
public import CartanDetection.FundamentalModules

@[expose] public section
noncomputable section
namespace CartanDetection

open Manifold
open scoped Manifold ContDiff

/-- The orbit representatives in their original list order. The complementary
indices are precisely the odd factors of the datum. -/
def representativeIndices {n q : ℕ} (c : Fin q ↪ Fin n) : List (Fin n) := by
  classical exact (List.finRange n).filter (fun i => i ∉ Set.range c)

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

/-- TODO: make the compatible root choices, use the non-representatives of involution
orbits for the V's, and split the signed coefficients of J_G / Δ_K to construct W. -/
def construction {X : SymmetricSpace} (P : Presentation X) : Construction P := by sorry


end CartanDetection
