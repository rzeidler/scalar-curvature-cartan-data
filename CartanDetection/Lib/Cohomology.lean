module
public import CartanDetection.Lib.Roots
public import CartanDetection.Lib.Orientation
public import CartanDetection.Lib.RightSlant
public import CartanDetection.Lib.CoverCharacter

/-! The cohomological input and the degree detection class of a Cartan datum. -/
@[expose] public section
noncomputable section
open DirectSum AlgebraicTopology CategoryTheory
namespace CartanDetection

attribute [instance] Presentation.simplyConnected

def groupOrientation (H : CompactLie) [SimplyConnectedSpace H.G] : Total H.G :=
  DirectSum.of _ H.dim (normalizedTopClass (chosenOrientation H.G H.E))

def spaceOrientation (X : SymmetricSpace) : Total X.M :=
  DirectSum.of _ X.dim (normalizedTopClass (chosenOrientation X.M X.E))

/-- Descent of the Cartan map gK ↦ g σ(g)⁻¹ through the quotient projection. -/
def cartanMap {X : SymmetricSpace} (P : Presentation X) :
    {c : C(X.M, P.group.G) // ∀ g, c (P.proj g) = g * (P.sigma g)⁻¹} := by
  let π : C(P.group.G, X.M) := ⟨P.proj, P.projSmooth.continuous⟩
  have hπ : Topology.IsQuotientMap π :=
    .of_surjective_continuous P.onto π.continuous
  let F : C(P.group.G, P.group.G) :=
    ⟨fun g => g * (P.sigma g)⁻¹, continuous_id.mul P.sigmaSmooth.continuous.inv⟩
  have hf : Function.FactorsThrough F π := by
    intro g h e
    have he := (P.fiber g h).mp e
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at he
    change g * (P.sigma g)⁻¹ = h * (P.sigma h)⁻¹
    simp [he, mul_assoc]
  exact ⟨hπ.lift F hf, fun g => DFunLike.congr_fun (hπ.lift_comp F hf) g⟩

namespace Rational

/-- The ordinary even Chern character of the mapping-torus bundle on G × S¹. -/
def clutchedEvenCharacter {H : CompactLie} (ρ : UnitaryRep H) :
    {c : Total (H.G × AddCircle (1 : ℝ)) // ∀ n, Odd n → c n = 0} :=
  Chern.character (Clutching.bundleCore ρ) (H.dim + 1)

def oddCharacter {H : CompactLie} (ρ : UnitaryRep H) : Total H.G :=
  rightSlant H.G (AddCircle (1 : ℝ)) 1 circleCircuit (clutchedEvenCharacter ρ).val

def FundamentalOrientationIdentity {H : CompactLie} [SimplyConnectedSpace H.G]
    (rs : List (UnitaryRep H)) : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧ groupOrientation H = c • orderedProduct (rs.map oddCharacter)

/-- The single black box. Quantifies over the specified ordered fundamental representations,
not over arbitrary cohomological generators. -/
def OrientationInput : Prop := ∀ (H : CompactLie) [SimplyConnectedSpace H.G]
    (rs : List (UnitaryRep H)), IsOrderedFundamental H rs → FundamentalOrientationIdentity rs

def cartanPullback {X : SymmetricSpace} (P : Presentation X) := pullback (cartanMap P).val

def oddProduct {X : SymmetricSpace} {P : Presentation X} (D : CartanDatum P) : Total X.M :=
  orderedProduct (List.ofFn (fun j => cartanPullback P (oddCharacter (D.V j))))

def detectionClass {X : SymmetricSpace} {P : Presentation X} (D : CartanDatum P) : Total X.M :=
  cup (coverCharacter P D.even - coverCharacter P D.odd) (oddProduct D)

def DegreeDetecting {X : SymmetricSpace} {P : Presentation X} (D : CartanDatum P) : Prop :=
  ∃ a : ℚ, a ≠ 0 ∧ detectionClass D = a • spaceOrientation X

end Rational
end CartanDetection
