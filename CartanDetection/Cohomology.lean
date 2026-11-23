module
public import CartanDetection.Datum
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.DirectSum.Module

/-! TauCeti rational singular cohomology and its Alexander–Whitney cup product, extended to
finite sums of homogeneous classes. No K-groups are used in the interface. -/
@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory DirectSum
namespace CartanDetection

abbrev QCoeff := 𝟙_ (ModuleCat.{0} ℚ)
abbrev Cohomology (Y : Type) [TopologicalSpace Y] (n : ℕ) :=
  ((TopCat.of Y).singularCohomology QCoeff ℚ QCoeff n).carrier
abbrev Total (Y : Type) [TopologicalSpace Y] := ⨁ n : ℕ, Cohomology Y n

def cup {Y : Type} [TopologicalSpace Y] (a b : Total Y) : Total Y := by
  classical
  exact ∑ p ∈ a.support, ∑ q ∈ b.support, DirectSum.of _ (p + q)
    ((TopCat.of Y).singularCup ℚ (λ_ QCoeff).inv (λ_ QCoeff).hom p q _ rfl (a p) (b q))

def cupUnit (Y : Type) [TopologicalSpace Y] : Total Y :=
  DirectSum.of _ 0 (((TopCat.of Y).singularCochainComplex QCoeff ℚ QCoeff).homologyπ 0
    ((TopCat.of Y).constSingularCocycle ℚ (𝟙 QCoeff)))

def orderedProduct {Y : Type} [TopologicalSpace Y] (xs : List (Total Y)) : Total Y :=
  xs.foldr cup (cupUnit Y)

/-- TODO: choose an orientation and take its normalized cohomological orientation class. -/
def groupTop (H : CompactLie) [SimplyConnectedSpace H.G] :
    {u : Cohomology H.G H.dim // u ≠ 0} := by sorry
/-- TODO: as for `groupTop`, now for the base. -/
def spaceTop (X : SymmetricSpace) : {u : Cohomology X.M X.dim // u ≠ 0} := by sorry

attribute [instance] Presentation.simplyConnected

def groupOrientation (H : CompactLie) [SimplyConnectedSpace H.G] : Total H.G :=
  DirectSum.of _ H.dim (groupTop H).val
def spaceOrientation (X : SymmetricSpace) : Total X.M := DirectSum.of _ X.dim (spaceTop X).val

/-- TODO: ordered lists of the fundamental representations for choices of a maximal torus,
positive system and enumeration of its simple roots (one entry per root, no repetitions). -/
def IsOrderedFundamental (H : CompactLie) (rs : List (UnitaryRep H)) : Prop := by sorry

/-- TODO: slant the ordinary rational Chern character of the bundle clutched by ρ with [S¹]. -/
def oddCharacter {H : CompactLie} (ρ : UnitaryRep H) : Total H.G := by sorry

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

def pullback {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    Total B →ₗ[ℚ] Total A :=
  DirectSum.lmap (fun n => (TopCat.singularCohomologyMap (R := QCoeff) (M := QCoeff)
    (k := ℚ) (TopCat.ofHom f) n).hom)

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
