module
public import CartanDetection.Lib.IsotropyTorus
public import CartanDetection.Lib.ChernCharacter
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-! The fundamental class of the isotropy torus in its integral circle coordinates.
Start with the positive point class in rank zero and append one positive circuit at a time. -/
@[expose] public section
noncomputable section
open AlgebraicTopology CategoryTheory
namespace CartanDetection

def mapRationalHomology {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A,B)) (n : ℕ) :
    RationalHomology A n →ₗ[ℚ] RationalHomology B n :=
  (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj QCoeff).map (TopCat.ofHom f)).hom

def circleProductCircuit : (n : ℕ) → RationalHomology (Fin n → Circle) n
  | 0 => TauCeti.singularHomology₀Section QCoeff (X := TopCat.of (Fin 0 → Circle)) 1 (1 : ℚ)
  | n+1 =>
    let append : C((Fin n → Circle) × Clutching.T, Fin (n+1) → Circle) :=
      ⟨fun z => Fin.snoc z.1 z.2.toCircle,
        continuous_fst.finSnoc (A := fun _ => Circle) (AddCircle.continuous_toCircle.comp continuous_snd)⟩
    mapRationalHomology append _ (unitCross (A := TopCat.of (Fin n → Circle))
      (D := TopCat.of Clutching.T) rfl (circleProductCircuit n) circleCircuit)

/-- The ordered product of positive circuits, mapped to the maximal torus. -/
def torusFundamentalClass {X : SymmetricSpace} (P : Presentation X) :
    RationalHomology (TK P) (Module.finrank ℝ (torusLie P)) :=
  mapRationalHomology ⟨(isotropyTorusCoordinates P).symm, (isotropyTorusCoordinates P).symm.continuous⟩ _
    (circleProductCircuit _)

end CartanDetection
