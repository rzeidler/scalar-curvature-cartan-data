module
public import CartanDetection.Lib.RealPeriods
public import CartanDetection.Lib.DeckPeriod
public import CartanDetection.Lib.DeckGenerators
public import CartanDetection.Lib.LiftedPair

/-! Compactness of the universal covering group of the transitive isometry component.
Its kernel is finitely generated abelian. Any free summand would give a nonzero real
period, which extends by Haar averaging and is ruled out by the reflection and effectivity. -/
@[expose] public section
noncomputable section
open Function TauCeti
namespace CartanDetection

/-- For a finitely generated abelian group, real characters detect every free factor. -/
theorem finite_of_trivial_real_characters (A : Type) [CommGroup A] [Group.FG A]
    (ht : ∀ χ : A →* Multiplicative ℝ, χ = 1) : Finite A := by
  obtain ⟨ι,j,hι,hj,p,hp,e,⟨k⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  let : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : IsEmpty j := by
    refine ⟨fun t => ?_⟩
    let χ : A →* Multiplicative ℝ := ((Int.castAddHom ℝ).toMultiplicative).comp
      ((Pi.evalMonoidHom _ t).comp ((MonoidHom.fst _ _).comp k.toMonoidHom))
    let a := k.symm (fun _ => Multiplicative.ofAdd (1 : ℤ),1)
    have h : (χ a).toAdd = 1 := by simp [χ,a]
    have h' := DFunLike.congr_fun (ht χ) a
    rw [h'] at h; exact zero_ne_one h
  exact Finite.of_injective k k.injective

namespace SymmetricSpace
variable (X : SymmetricSpace)

theorem acting_piOne_finite : Finite (FundamentalGroup X.isomComponent 1) := by
  let p := X.inhabited.some
  let : ChartedSpace (X.E × X.stabilizerLieModel p) X.isomComponent := IsometryAtlas.charts X p
  let : LocallyCompactSpace (X.E × X.stabilizerLieModel p) := inferInstanceAs (LocallyCompactSpace (X.actingGroup p).E)
  let : LocallyCompactSpace X.liftedGroup := ChartedSpace.locallyCompactSpace (X.E × X.stabilizerLieModel p) _
  let q := UniversalCover.projHom (G := X.isomComponent)
  let : DiscreteTopology q.toMonoidHom.ker := UniversalCover.discreteTopology_ker_projHom
  let k := UniversalCover.kerProjHomEquivFundamentalGroup (G := X.isomComponent)
  let := X.acting_piOne_fg
  refine finite_of_trivial_real_characters _ fun χ => ?_
  have hs : Surjective q := UniversalCover.coe_projHom (G := X.isomComponent) ▸ UniversalCover.proj_surjective
  obtain ⟨f,hf⟩ := DeckPeriod.extend q UniversalCover.isCoveringMap_projHom.isOpenMap hs
    UniversalCover.ker_projHom_le_center (χ.comp k.toMonoidHom)
  have he := X.lifted_realCharacter_trivial p f
  ext a
  obtain ⟨n,rfl⟩ := k.surjective a
  exact (hf n).symm.trans (DFunLike.congr_fun he n.val)

/-- Compactness upstairs, not just a compactness criterion. -/
instance liftedGroupCompact : CompactSpace X.liftedGroup := X.liftedGroup_compact_iff.mpr X.acting_piOne_finite

end SymmetricSpace
end CartanDetection
