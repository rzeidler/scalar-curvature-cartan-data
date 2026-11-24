module
public import CartanDetection.Datum
public import CartanDetection.Orientation
public import CartanDetection.RightSlant
public import TauCeti.AlgebraicTopology.Singular.AddCircle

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

/-- TODO: ordered lists of the fundamental representations for choices of a maximal torus,
positive system and enumeration of its simple roots (one entry per root, no repetitions). -/
def IsOrderedFundamental (H : CompactLie) (rs : List (UnitaryRep H)) : Prop := by sorry

/-- TODO: ordinary even Chern character of the bundle on G × S¹ clutched by ρ. -/
def clutchedEvenCharacter {H : CompactLie} (ρ : UnitaryRep H) :
    {c : Total (H.G × AddCircle (1 : ℝ)) // ∀ n, Odd n → c n = 0} := by sorry

/-- The positive circuit t ↦ [t] on the period-one circle, with rational coefficients. -/
def circleCircuit : RationalHomology (AddCircle (1 : ℝ)) 1 :=
  rationalizeHomology _ 1 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map
    (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap : ℤ →ₗ[ℤ] ULift.{0} ℤ))).app
      (TopCat.of (AddCircle (1 : ℝ))) (AddCircle.fundamentalClass 1))

def oddCharacter {H : CompactLie} (ρ : UnitaryRep H) : Total H.G :=
  rightSlant H.G (AddCircle (1 : ℝ)) 1 circleCircuit (clutchedEvenCharacter ρ).val

def FundamentalOrientationIdentity {H : CompactLie} [SimplyConnectedSpace H.G]
    (rs : List (UnitaryRep H)) : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧ groupOrientation H = c • orderedProduct (rs.map oddCharacter)

/-- The single black box. Quantifies over the specified ordered fundamental representations,
not over arbitrary cohomological generators. -/
def OrientationInput : Prop := ∀ (H : CompactLie) [SimplyConnectedSpace H.G]
    (rs : List (UnitaryRep H)), IsOrderedFundamental H rs → FundamentalOrientationIdentity rs

/-- Descent of the Cartan map gK ↦ g σ(g)⁻¹ through the quotient projection. -/
def cartanMap {X : SymmetricSpace} (P : Presentation X) :
    {c : C(X.M, P.group.G) // ∀ g, c (P.proj g) = g * (P.sigma g)⁻¹} := by sorry

def cartanPullback {X : SymmetricSpace} (P : Presentation X) := pullback (cartanMap P).val
/-- TODO: rational Chern–Weil character for the cover module and principal bundle G → X. -/
def coverCharacter {X : SymmetricSpace} (P : Presentation X) (W : UnitaryRep (spinCover P).H) :
    Total X.M := by sorry

def oddProduct {X : SymmetricSpace} {P : Presentation X} (D : CartanDatum P) : Total X.M :=
  orderedProduct (List.ofFn (fun j => cartanPullback P (oddCharacter (D.V j))))

def detectionClass {X : SymmetricSpace} {P : Presentation X} (D : CartanDatum P) : Total X.M :=
  cup (coverCharacter P D.even - coverCharacter P D.odd) (oddProduct D)

def DegreeDetecting {X : SymmetricSpace} {P : Presentation X} (D : CartanDatum P) : Prop :=
  ∃ a : ℚ, a ≠ 0 ∧ detectionClass D = a • spaceOrientation X

end CartanDetection
