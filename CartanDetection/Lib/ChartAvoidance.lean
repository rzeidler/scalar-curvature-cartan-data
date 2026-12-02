module
public import CartanDetection.Lib.RegularPaths
public import CartanDetection.Lib.WallAvoidance
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
public import TauCeti.Geometry.Manifold.Topology
public import CartanDetection.Lib.PolarLifting

/-! Chart form of path avoidance: codimension at least two is checked on smooth
parameterizations of the singular strata. No assumption about the homotopy
classes of regular paths is made. -/
@[expose] public section
noncomputable section
open Set Metric
namespace CartanDetection.Helgason
variable {Y E : Type} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E Y]

/-- In each chart cover the image of the singular locus by at most countably
many smooth images of codimension at least two. -/
def ThinInCharts (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Y]
    (S : Set Y) := ∀ y : Y, let e := chartAt E y; Thin (e '' (e.source ∩ S))

private theorem patch {R O : Set Y} (h : ThinInCharts E Rᶜ) (ho : IsOpen O) {y : Y} (hy : y ∈ O) :
    ∃ W : Set Y, W ⊆ O ∧ IsOpen W ∧ y ∈ W ∧ IsPathConnected (W ∩ R) := by
  let e := chartAt E y
  have ey : y ∈ e.source := mem_chart_source ..
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage_symm ho) (e y)
    ⟨e.map_source ey,show e.symm (e y) ∈ O by rwa [e.left_inv ey]⟩
  let B := ball (e y) r
  have bt : B ⊆ e.target := sub.trans inter_subset_left
  let S := e '' (e.source ∩ Rᶜ)
  have hc : IsPathConnected (B \ S) := (h y).pathConnected_sdiff isOpen_ball (nonempty_ball.mpr hr) (convex_ball ..)
  refine ⟨e.symm '' B,fun _ ⟨p,hp,eq⟩ => eq ▸ (sub hp).2,e.isOpen_image_symm_of_subset_target isOpen_ball bt,
    ⟨_,mem_ball_self hr,e.left_inv ey⟩,?_⟩
  have eq : e.symm '' (B \ S) = (e.symm '' B) ∩ R := by
    ext x; constructor
    · rintro ⟨p,⟨hp,hn⟩,rfl⟩; refine ⟨⟨_,hp,rfl⟩,?_⟩
      by_contra no
      exact hn ⟨_,⟨e.map_target (bt hp),no⟩,e.right_inv (bt hp)⟩
    · rintro ⟨⟨p,hp,rfl⟩,hR⟩
      refine ⟨p,⟨hp,?_⟩,rfl⟩
      rintro ⟨z,⟨hz,hn⟩,rfl⟩; exact hn (e.left_inv hz ▸ hR)
  exact eq ▸ hc.image' (e.continuousOn_symm.mono (sdiff_subset.trans bt))

theorem ThinInCharts.regular_dense {R : Set Y} (h : ThinInCharts E Rᶜ) : Dense R := by
  intro y; apply _root_.mem_closure_iff.mpr
  intro O hO hy
  obtain ⟨_,sub,_,_,hc⟩ := patch h hO hy
  obtain ⟨z,hz,hR⟩ := hc.nonempty
  exact ⟨z,sub hz,hR⟩

theorem ThinInCharts.regular_pathConnected [ConnectedSpace Y] {R : Set Y}
    (h : ThinInCharts E Rᶜ) (ho : IsOpen R) : IsPathConnected R := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  apply pathConnected_of_local_deletion ho h.regular_dense
  intro y
  obtain ⟨W,_,hW,hy,hc⟩ := patch h isOpen_univ (mem_univ y)
  exact ⟨W,hW,hy,hc.isConnected.isPreconnected⟩

theorem ThinInCharts.regular_ray {R : Set Y} (h : ThinInCharts E Rᶜ) (y : Y) :
    ∃ p, ∃ γ : Path y p, ∀ t : unitInterval, 0 < t.val → γ t ∈ R := by
  let e := chartAt E y
  have ey : y ∈ e.source := mem_chart_source ..
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp e.open_target (e y) (e.map_source ey)
  obtain ⟨p,l,hl,hn⟩ := (h y).accessible isOpen_ball (convex_ball (e y) r) (mem_ball_self hr)
  have ht (t) : l t ∈ e.target := sub (hl t)
  let lift : Path y (e.symm p) := ⟨⟨fun t => e.symm (l t),e.continuousOn_symm.comp_continuous l.continuous ht⟩,
    (congrArg e.symm l.source).trans (e.left_inv ey),congrArg e.symm l.target⟩
  refine ⟨_,lift,fun t hpos => ?_⟩
  by_contra no
  exact hn t hpos ⟨_,⟨e.map_target (ht t),no⟩,e.right_inv (ht t)⟩

open TauCeti
open scoped Manifold

/-- Path avoidance relative to both endpoints. Lift to the universal cover,
join there through the complement, and descend a homotopy. This does not
require either endpoint to be regular, or the base to be simply connected. -/
theorem ThinInCharts.regular_representative [PathConnectedSpace Y] {R : Set Y}
    (h : ThinInCharts E Rᶜ) (ho : IsOpen R) {a b : Y} (γ : Path a b) :
    ∃ δ : Path a b, γ.Homotopic δ ∧ ∀ t : Time, δ (timeInclusion t) ∈ R := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  let : SemilocallySimplyConnectedSpace Y := (𝓘(ℝ,E)).semilocallySimplyConnectedSpace Y
  let p : UniversalCover a → Y := UniversalCover.proj
  have cov : IsCoveringMap p := UniversalCover.isCoveringMap a
  let e := cov.isLocalHomeomorph
  have lifted : ThinInCharts E (p ⁻¹' R)ᶜ := by
    intro x
    apply (h (p x)).mono
    rintro _ ⟨y,⟨hy,hR⟩,rfl⟩
    refine ⟨p y,⟨?_,hR⟩,(e.chartAt_chartedSpaceComap_apply (H := E) x y).symm⟩
    rw [e.chartAt_chartedSpaceComap,OpenPartialHomeomorph.trans_source] at hy
    simpa using hy.2
  let z := (UniversalCover.basepointLift a).val
  have hpa : p z = a := UniversalCover.proj_basepointLift a
  obtain ⟨L,hL,h0⟩ := cov.exists_path_lifts γ.toContinuousMap z (γ.source.trans hpa.symm)
  let l : Path z (L 1) := ⟨L,h0,rfl⟩
  obtain ⟨_,u,hu⟩ := lifted.regular_ray z
  obtain ⟨_,v,hv⟩ := lifted.regular_ray (L 1)
  obtain ⟨δ,hδ⟩ := accessible_join (lifted.regular_pathConnected (ho.preimage cov.continuous)) u v hu hv
  let proj : C(UniversalCover a,Y) := ⟨p,cov.continuous⟩
  have he : p (L 1) = b := (congrFun hL 1).trans γ.target
  have hom := ((SimplyConnectedSpace.paths_homotopic l δ).map proj).pathCast hpa.symm he.symm
  have eq : (l.map proj.continuous).cast hpa.symm he.symm = γ := Path.ext (funext (congrFun hL))
  exact ⟨_,eq ▸ hom,hδ⟩

end CartanDetection.Helgason
