module
public import CartanDetection.Lib.FixedConnected
public import CartanDetection.Lib.LiftedCompact
public import CartanDetection.Lib.OrbitMetric
public import CartanDetection.Lib.LiftedCartan

/-! Apply fixed-group connectedness upstairs. The stabilizer is the full fixed group, not just a
finite-index subgroup. Therefore the descended Cartan map is injective. -/
@[expose] public section
noncomputable section
namespace CartanDetection.SymmetricSpace
open Manifold Function Set
open scoped Manifold ContDiff

private theorem fixed_conn_of_model {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] [ChartedSpace E G]
    {J : ModelWithCorners ℝ E E} (he : J = model E) [LieGroup J ∞ G] (s : G ≃* G) (hs : Involutive s) (hsm : ContMDiff J J ∞ s) :
    PathConnectedSpace (s.toMonoidHom.eqLocus (MonoidHom.id G)) := by
  subst J
  let A : CompactLie := { E := E, G := G }
  letI : SimplyConnectedSpace A.G := inferInstanceAs (SimplyConnectedSpace G)
  exact Helgason.fixed_pathConnected A ⟨s.toMonoidHom,hsm⟩ hs

variable (X : SymmetricSpace) (p : X.M)

attribute [local instance] IsometryAtlas.charts IsometryAtlas.lieGroup liftedLieGroup

instance liftedFixed_pathConnected : PathConnectedSpace (X.liftedFixed p) := by
  letI : ChartedSpace (X.E × X.stabilizerLieModel p) X.isomComponent := IsometryAtlas.charts X p
  letI : ChartedSpace (X.E × X.stabilizerLieModel p) X.liftedGroup := TauCeti.UniversalCover.instChartedSpace _
  letI : LieGroup (IsometryAtlas.I X p) ∞ X.liftedGroup := X.liftedLieGroup p
  letI : FiniteDimensional ℝ (X.E × X.stabilizerLieModel p) := (X.actingGroup p).modelFinite
  exact fixed_conn_of_model (J := IsometryAtlas.I X p) modelWithCornersSelf_prod.symm
    (X.liftedInvolution p).toMulEquiv (X.liftedInvolution_square p) (X.liftedInvolution_smooth p)

theorem liftedFixed_eq_stabilizer : X.liftedFixed p = X.liftedStabilizer p := by
  refine le_antisymm ?_ (X.liftedStabilizer_le_fixed p)
  rw [X.liftedStabilizer_eq_fixedComponent]; intro g hg
  refine ⟨⟨g,hg⟩,?_,rfl⟩
  change (⟨g,hg⟩ : X.liftedFixed p) ∈ connectedComponent 1
  rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial

theorem liftedCartan_injective : Injective (X.liftedCartan p).val :=
  (X.injective_liftedCartan_iff p).mpr (X.liftedFixed_eq_stabilizer p).le

end CartanDetection.SymmetricSpace
