module
public import CartanDetection.Lib.IsotropyTorus
public import CartanDetection.Lib.Orientation
public import CartanDetection.Lib.RightSlant
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.AlgebraicTopology.NotSimplyConnected

/-! The closed homogeneous flag manifold. The principal torus fibration makes it simply
connected: π₁(G) and π₀(T) are trivial. This provides the fundamental class used in the Gysin map. -/
@[expose] public section
noncomputable section
open Manifold CategoryTheory Set
open scoped ContDiff Manifold
namespace CartanDetection
namespace FlagManifold
variable {X : SymmetricSpace} (P : Presentation X)

instance closedTorus : IsClosed (isotropyTorus P : Set P.group.G) :=
  (isotropyTorus_isTorus P).isCompact.isClosed

abbrev E := Subgroup.QuotientModelSpace (model P.group.E) (isotropyTorus P)

instance charts : ChartedSpace (E P) (Flag P) :=
  Subgroup.quotientChartedSpaceOfIsClosed (model P.group.E) (closedTorus P)

instance smooth : IsManifold (model (E P)) ∞ (Flag P) :=
  Subgroup.isManifold_quotientOfIsClosed (I := model P.group.E) (closedTorus P)

def π : TopCat.of P.group.G ⟶ TopCat.of (Flag P) :=
  TopCat.ofHom ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩

theorem fibration : TauCeti.TopCat.serreFibrations (π P) := by
  apply TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization (F := TK P)
  intro x
  have h := Subgroup.isSubmersion_quotientMk (I := model P.group.E) (closedTorus P)
  obtain ⟨U, ho, hx, s, hs, hr⟩ := h.exists_contMDiffOn_section_of_surjective QuotientGroup.mk_surjective x
  have he (g k : P.group.G) : π P g = π P k ↔ g⁻¹*k ∈ isotropyTorus P := QuotientGroup.eq
  let e := (isotropyTorus P).localSectionTrivializationOfCosetFibers (π P).hom.continuous he
    U ho s hs.continuousOn hr
  have heU : e.baseSet = U := (isotropyTorus P).localSectionTrivializationOfCosetFibers_baseSet
    (hπ := (π P).hom.continuous) (hK := he) (hsec := hr)
  exact ⟨e, heU.symm ▸ hx⟩

theorem connectedFiber (g : P.group.G) : PathConnectedSpace ((π P).fiber (π P g)) := by
  let : PathConnectedSpace (TK P) := (isotropyTorusCoordinates P).symm.toHomeomorph.pathConnectedSpace
  let f (t : TK P) : (π P).fiber (π P g) :=
    ⟨g * t.val, QuotientGroup.eq.mpr (by simp : (g * t.val)⁻¹ * g ∈ isotropyTorus P)⟩
  have hf : Function.Surjective f := by
    intro x
    have he : g⁻¹*x.val ∈ isotropyTorus P := QuotientGroup.eq.mp
      (show (π P) g = (π P) x.val from x.prop.symm)
    exact ⟨⟨_, he⟩, Subtype.ext (mul_inv_cancel_left _ _)⟩
  exact hf.pathConnectedSpace ((continuous_const.mul continuous_subtype_val).subtype_mk _)

attribute [local instance] Presentation.simplyConnected

instance simplyConnected : SimplyConnectedSpace (Flag P) := by
  apply TauCeti.simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.mpr
  refine ⟨QuotientGroup.mk_surjective.pathConnectedSpace QuotientGroup.continuous_mk, ?_⟩
  intro x
  obtain ⟨g, rfl⟩ := (QuotientGroup.mk_surjective x)
  let e : (π P).fiber (π P g) := ⟨g, rfl⟩
  let := connectedFiber P g
  have : Subsingleton (HomotopyGroup (Fin 0) ((π P).fiber (π P g)) e) :=
    (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).1 inferInstance
  have : Subsingleton (HomotopyGroup (Option (Fin 0)) P.group.G g) :=
    (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).injective.subsingleton
  have hs := TauCeti.TopCat.surjective_homotopyGroupMap_of_subsingleton (N := Fin 0)
    (fibration P) (e := e)
  exact (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).subsingleton_congr.mp hs.subsingleton

def fundamentalClass : RationalHomology (Flag P) (Module.finrank ℝ (E P)) :=
  rationalizeHomology _ _ ((chosenOrientation (Flag P) (E P)).fundamentalClass rfl)

end FlagManifold
end CartanDetection
