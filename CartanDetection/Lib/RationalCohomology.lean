module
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

namespace Rational

def pullback {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    Total B →ₗ[ℚ] Total A :=
  DirectSum.lmap (fun n => (TopCat.singularCohomologyMap (R := QCoeff) (M := QCoeff)
    (k := ℚ) (TopCat.ofHom f) n).hom)

end Rational
end CartanDetection
