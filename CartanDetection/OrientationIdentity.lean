module
public import CartanDetection.Lib.OrientationAssembly
public import CartanDetection.Lib.PointTransport
public import CartanDetection.DetectingCartanDatum

/-! The orientation identity for fundamental data, proved from the degree machinery of the trivial
presentation of the point (no appeal to Atiyah–Hodgkin). For a compact simply connected Lie
group `H`, a maximal torus `T` and a regular element `u₀` of its Lie algebra, the product of the
odd characters of the fundamental representations of a fundamental datum for `(T, u₀)` is a
nonzero multiple of a unit top class.

In particular the hypothesis `FundamentalOrientationIdentity (construction P).reps` of
`degreeDetecting_of_orientation` holds for every presentation `P`. The main theorem
`exists_detecting_cartan_datum` and the definition `OrientationInput` are left unchanged. -/
@[expose] public section
noncomputable section
open TauCeti TauCeti.Lie
namespace CartanDetection

/-- **The orientation identity for fundamental data.** For a compact simply connected Lie group
`H`, a maximal torus `T`, a regular element `u₀` of its Lie algebra and a fundamental datum for
`(T, u₀)`, the product of the odd characters of the fundamental representations is a nonzero
multiple of a unit top class. -/
theorem fundamentalOrientationIdentity_of_fundamentalData (H : CompactLie)
    [SimplyConnectedSpace H.G] {T : Subgroup H.G} (hT : IsMaximalTorus T) {u₀ : subgroupLie H T}
    (hreg : ∀ α ∈ adjointRoots H T ⊤, α u₀ ≠ 0) (d : FundamentalData H T u₀) :
    FundamentalOrientationIdentity (List.ofFn d.rep) := by
  obtain ⟨d₀, hd⟩ := exists_pointFundamental H hT hreg d
  have h := OrientationAssembly.orientation_of_pointFundamental H d₀
  rwa [hd] at h

/-- **The orientation identity for the constructed fundamental representations.** -/
theorem fundamentalOrientationIdentity_construction {X : SymmetricSpace} (P : Presentation X) :
    FundamentalOrientationIdentity (construction P).reps := by
  have h := fundamentalOrientationIdentity_of_fundamentalData P.group
    (ambientTorus_isMaximalTorus P) (chamberPoint_regular_ambient P) (constructionData P).fund
  change FundamentalOrientationIdentity (constructionData P).reps
  rwa [(constructionData P).reps_eq]

/-- Degree detection for the constructed Cartan datum, without the orientation input. -/
theorem degreeDetecting_construction {X : SymmetricSpace} (P : Presentation X) :
    DegreeDetecting (construction P).datum :=
  degreeDetecting_of_orientation P (fundamentalOrientationIdentity_construction P)

end CartanDetection
