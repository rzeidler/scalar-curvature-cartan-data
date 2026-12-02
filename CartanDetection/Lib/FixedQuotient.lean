module
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Manifold.Submersion.Descent
public import TauCeti.Topology.Algebra.Group.Quotient.LocalSection
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-! Reduction in the fixed-group connectedness argument, for the quotient by the full closed subgroup,
without assuming it connected. A based contraction in that quotient joins each
element of the subgroup to 1 by the fibration boundary sequence. -/
@[expose] public section
noncomputable section
open Set Manifold TauCeti
open scoped ContDiff Manifold
namespace CartanDetection.Helgason
variable {G E H : Type} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [J.Boundaryless] [ChartedSpace H G] [LieGroup J ∞ G]
    (K : Subgroup G)

def quotientMap {G : Type} [Group G] [TopologicalSpace G] (K : Subgroup G) :
    TopCat.of G ⟶ TopCat.of (G ⧸ K) := TopCat.ofHom ⟨QuotientGroup.mk,QuotientGroup.continuous_mk⟩

omit [T2Space G] in
include J in
theorem quotient_serre (hK : IsClosed (K : Set G)) : TauCeti.TopCat.serreFibrations (quotientMap K) := by
  let := Subgroup.quotientChartedSpaceOfIsClosed J hK
  let := Subgroup.isManifold_quotientOfIsClosed (I := J) hK
  refine TopCat.mem_serreFibrations_of_exists_trivialization (F := K) fun x => ?_
  obtain ⟨U,ho,hx,s,hs,hr⟩ := (Subgroup.isSubmersion_quotientMk (I := J) hK).exists_contMDiffOn_section_of_surjective QuotientGroup.mk_surjective x
  have hp := (quotientMap K).hom.continuous
  have he (a b : G) : quotientMap K a = quotientMap K b ↔ a⁻¹*b ∈ K := QuotientGroup.eq
  let e := K.localSectionTrivializationOfCosetFibers hp he U ho s hs.continuousOn hr
  have eq : e.baseSet = U := K.localSectionTrivializationOfCosetFibers_baseSet (hπ := hp) (hK := he) (hsec := hr)
  exact ⟨e,eq.symm ▸ hx⟩

omit [T2Space G] in
include J in
theorem pathConnected_of_quotient_loops [PathConnectedSpace G] (hK : IsClosed (K : Set G))
    (h : ∀ γ : Path (quotientMap K 1) (quotientMap K 1), γ.Homotopic (Path.refl _)) : PathConnectedSpace K := by
  let q := quotientMap K
  let base : q.fiber (q 1) := ⟨1,rfl⟩
  have he (a : G) : a ∈ K ↔ q a = q 1 := by
    change a ∈ K ↔ (QuotientGroup.mk a : G ⧸ K) = QuotientGroup.mk 1
    rw [eq_comm,QuotientGroup.eq]; simp
  let r (x : q.fiber (q 1)) : K := ⟨x.val,(he _).mpr x.prop⟩
  have hc : Continuous r := continuous_subtype_val.subtype_mk _
  have : Subsingleton (FundamentalGroup _ (q 1)) := subsingleton_fundamentalGroup_iff.mpr h
  have hj (k : K) : Joined (1 : K) k := by
    let y : q.fiber (q 1) := ⟨k.val,(he _).mp k.prop⟩
    obtain ⟨c,hc'⟩ := (TopCat.joined_iff_mem_range_fibrationBoundary (quotient_serre J K hK)
      (e := base) y).mp (PathConnectedSpace.joined _ _)
    have : Subsingleton (HomotopyGroup (Option (Fin 0)) (G ⧸ K) (q 1)) :=
      (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).injective.subsingleton
    rw [Subsingleton.elim c ⟦GenLoop.const⟧, TopCat.fibrationBoundary_const] at hc'
    have hj' : Joined base y := by simpa only [GenLoop.const_apply, genLoopHomeoOfIsEmpty_symm_apply] using HomotopyGroup.mk_eq_mk_iff_joined.mp hc'
    exact hj'.map hc
  exact ⟨⟨1⟩,fun a b => (hj a).symm.trans (hj b)⟩

end CartanDetection.Helgason
