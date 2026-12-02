module
public import CartanDetection.Lib.Geometry
public import TauCeti.Geometry.Manifold.Submersion.Split
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.LocalSection
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.Geometry.Lie.Subgroup.Embedded

/-! The fixed group K and the principal projection G → X. Its fibre is
path-connected by the homotopy sequence, since G is connected and X simply connected. -/
@[expose] public section
noncomputable section
open Manifold Set CategoryTheory
open scoped ContDiff Manifold
namespace CartanDetection
namespace Presentation
variable {X : SymmetricSpace} (P : Presentation X)

def isotropy : Subgroup P.group.G := P.sigma.toMonoidHom.eqLocus (MonoidHom.id _)

theorem isotropy_closed : IsClosed (P.isotropy : Set P.group.G) :=
  isClosed_eq P.sigmaSmooth.continuous continuous_id

instance : CompactSpace P.isotropy := isCompact_iff_compactSpace.mp P.isotropy_closed.isCompact

/-- The induced Lie group, with the subspace topology, by the closed-subgroup theorem. -/
def isotropyLieData := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed
  (I := model P.group.E) P.isotropy_closed

theorem projection_submersion : IsSubmersion (model P.group.E) (model X.E) ∞ P.proj := by
  apply (P.projSmooth.isSubmersionOfComplement_of_surjective_mfderiv (by simp) ?_).isSubmersion
  intro g
  have h := (P.horizontalIsometry g).1
  change Function.Surjective (mfderiv (model P.group.E) (model X.E) (P.proj ∘ (g * ·)) 1) at h
  rw [mfderiv_comp 1 (P.projSmooth.mdifferentiable (by simp) _)
    (mdifferentiableAt_mul_left (I := model P.group.E))] at h
  have h' : Function.Surjective (mfderiv (model P.group.E) (model X.E) P.proj (g * 1)) := by
    intro v
    obtain ⟨w, hw⟩ := h v
    exact ⟨_, hw⟩
  exact (mul_one g) ▸ h'

theorem exists_isotropy_trivialization (x : X.M) :
    ∃ e : Bundle.Trivialization P.isotropy P.proj, x ∈ e.baseSet := by
  obtain ⟨U, ho, hx, s, hs, hr⟩ :=
    P.projection_submersion.exists_contMDiffOn_section_of_surjective P.onto x
  have hf (a b : P.group.G) : P.proj a = P.proj b ↔ a⁻¹ * b ∈ P.isotropy := P.fiber a b
  exact ⟨P.isotropy.localSectionTrivializationOfCosetFibers P.projSmooth.continuous hf
    U ho s hs.continuousOn hr, by simpa using hx⟩

def projectionHom : TopCat.of P.group.G ⟶ TopCat.of X.M :=
  TopCat.ofHom ⟨P.proj, P.projSmooth.continuous⟩

theorem projection_serreFibration : TauCeti.TopCat.serreFibrations P.projectionHom :=
  TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization P.exists_isotropy_trivialization

/-- Exactness at π₀(K): every component comes from π₁(X), which is trivial. -/
instance isotropy_pathConnected : PathConnectedSpace P.isotropy := by
  let p := P.projectionHom
  let b := P.proj 1
  have hf (g : P.group.G) : p g = b ↔ g ∈ P.isotropy := by
    change P.proj g = P.proj 1 ↔ P.sigma g = g
    simpa only [inv_one, one_mul] using eq_comm.trans (P.fiber 1 g)
  let e : p.fiber b ≃ₜ P.isotropy := Homeomorph.setCongr (Set.ext hf)
  let e₀ : p.fiber b := ⟨1, rfl⟩
  let : SimplyConnectedSpace P.group.G := P.simplyConnected
  have hj (y : p.fiber b) : Joined e₀ y := by
    obtain ⟨c, hc⟩ := (TauCeti.TopCat.joined_iff_mem_range_fibrationBoundary
      P.projection_serreFibration (e := e₀) y).mp (PathConnectedSpace.joined _ _)
    have : Subsingleton (HomotopyGroup (Option (Fin 0)) X.M b) :=
      (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).injective.subsingleton
    rw [Subsingleton.elim c ⟦GenLoop.const⟧, TauCeti.TopCat.fibrationBoundary_const] at hc
    have h := HomotopyGroup.mk_eq_mk_iff_joined.mp hc
    simpa only [GenLoop.const_apply, genLoopHomeoOfIsEmpty_symm_apply] using h
  exact ⟨⟨1⟩, fun x y => by
    simpa using (((hj (e.symm x)).symm.trans (hj (e.symm y))).map e.continuous)⟩

end Presentation
end CartanDetection
