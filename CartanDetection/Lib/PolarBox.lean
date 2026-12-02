module
public import CartanDetection.Lib.PolarCriterion
public import CartanDetection.Lib.RadialNeighborhood
public import CartanDetection.Lib.PolarLattice

/-! Use all radial cells adjacent to zero together. Their union with their
internal walls is the open box cut out by `|root'| < 1/2`. On regular values
its compact closure works just as a single closed cell does: path lifting
cannot switch sheets. The normalization here is by 2π on the full torus. -/
@[expose] public section
noncomputable section
open Set Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff Topology
namespace CartanDetection.Helgason
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold
variable (U : CompactLie) (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)

/-- A full maximal torus containing the exponential of the maximal flat. -/
def ambientTorus := ((radialTorus_isTorus U s).exists_isMaximalTorus_le (model U.E)).choose

theorem ambientTorus_maximal : IsMaximalTorus (ambientTorus U s) :=
  ((radialTorus_isTorus U s).exists_isMaximalTorus_le (model U.E)).choose_spec.1

abbrev ToralSpace := (lieSubalgebraOfSubgroup (I := model U.E) (ambientTorus U s)).toSubmodule

def flatInTorus : radialDirections U s →ₗ[ℝ] ToralSpace U s :=
  ((tangentCoords U).symm.toLinearMap.comp (radialDirections U s).subtype).codRestrict _ fun v => by
    obtain ⟨u,hu,he⟩ := v.prop
    change tangentCoords U u = v.val at he
    change (tangentCoords U).symm v.val ∈ _
    rw [← he,LinearEquiv.symm_apply_apply]
    rw [← lie_radialTorus U s] at hu
    exact lieSubalgebraOfSubgroup_mono
      ((radialTorus_isTorus U s).exists_isMaximalTorus_le (model U.E)).choose_spec.2 hu

theorem flatInTorus_injective : Function.Injective (flatInTorus U s) := fun _ _ e =>
  Subtype.ext ((tangentCoords U).symm.injective (congrArg Subtype.val e))

variable {ι M : Type} [Finite ι] [AddCommGroup M] [Module ℝ M]
    (P : RootPairing ι ℝ M (ToralSpace U s))

abbrev restriction (i : ι) := (P.root' i).comp (flatInTorus U s)

def rootBox : Set (radialDirections U s) := ⋂ i, restriction U s P i ⁻¹' Ioo (-(1/2)) (1/2)

theorem rootBox_open : IsOpen (rootBox U s P) := isOpen_iInter_of_finite fun i =>
  isOpen_Ioo.preimage (restriction U s P i).continuous_of_finiteDimensional

theorem rootBox_zero : 0 ∈ rootBox U s P := by simp [rootBox]

theorem rootBox_convex : Convex ℝ (rootBox U s P) := convex_iInter fun i =>
  (convex_Ioo ..).linear_preimage (restriction U s P i)

abbrev boxPolar := cellPolar U s (radialDirections U s) (rootBox U s P)

/-- Singular values of the compactified polar map, including failures of local
invertibility on the boundary of its parameter space. -/
def singularImage {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] (f : C(A,Y)) :=
  f '' {z | ¬ ∃ e : OpenPartialHomeomorph A Y, z ∈ e.source ∧ (f : A → Y) = e}

theorem singularImage_closed {A Y : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace Y] [T2Space Y] (f : C(A,Y)) : IsClosed (singularImage f) := by
  apply f.continuous.isClosedMap
  change IsClosed ({z | ∃ e : OpenPartialHomeomorph A Y, z ∈ e.source ∧ (f : A → Y) = e}ᶜ)
  apply IsOpen.isClosed_compl
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨e,hz,he⟩
  exact Filter.mem_of_superset (e.open_source.mem_nhds hz) fun p hp => ⟨e,hp,he⟩

/-- With the canonical radial space and its inclusion in a full maximal torus,
the two remaining Lie-theoretic inputs to fixed-group connectedness are now visible: a root
realization with its simply connected periods, and a codimension-two bound for
the singular image. No surjectivity, degree or loop-contraction premise. -/
theorem fixed_pathConnected_of_periods_and_walls [PathConnectedSpace U.G]
    (inv : Function.Involutive s) [P.IsRootSystem] [P.IsCrystallographic]
    (periods : ∀ v : ToralSpace U s, lieExp v.val = 1 → v ∈ P.corootSpan ℤ)
    (thin : letI := Subgroup.quotientChartedSpaceOfIsClosed (model U.E)
                      (show IsClosed ((fixed U s) : Set U.G) from isClosed_eq s.contMDiff_toFun.continuous continuous_id)
            ThinInCharts (QuotientModel U s) (singularImage (boxPolar U s P))) : PathConnectedSpace (fixed U s) := by
  let a := radialDirections U s
  let Q := rootBox U s P
  let F := boxPolar U s P
  let S := singularImage F
  have sep (v : a) (hv : ∀ i, P.root' i (flatInTorus U s v) = 0) : v = 0 := by
    have hh : flatInTorus U s v ∈ ⨅ i, (P.root' i).ker := by simpa using hv
    rw [← P.rootSpan_dualAnnihilator_map_eq_iInf_ker_root',RootPairing.rootSpan,
      RootPairing.IsRootSystem.span_root_eq_top,Submodule.dualAnnihilator_top,Submodule.map_bot] at hh
    exact (flatInTorus_injective U s) (hh.trans (map_zero _).symm)
  have zQ := rootBox_zero U s P
  have hw (i : ι) (v : a) (h : v ∈ Q) : |P.root' i (flatInTorus U s v)| ≠ 1/2 :=
    (abs_lt.mpr (mem_iInter.mp h i)).ne
  have hconn := (rootBox_convex U s P).isPreconnected
  have : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp (compact_closed_cell
    (restriction U s P) sep hconn (subset_closure zQ) (by norm_num : (0 : ℝ) < 1/2) hw)
  have cl : IsClosed ((fixed U s) : Set U.G) := isClosed_eq s.contMDiff_toFun.continuous continuous_id
  have hclosed := singularImage_closed F
  let := Subgroup.quotientChartedSpaceOfIsClosed (model U.E) cl
  have hthin : ThinInCharts (QuotientModel U s) Sᶜᶜ := by simpa [S,F] using thin
  let : PathConnectedSpace (U.G ⧸ fixed U s) := QuotientGroup.mk_surjective.pathConnectedSpace QuotientGroup.continuous_mk
  have hnh := polar_nhds_origin U s inv ((rootBox_open U s P).mem_nhds zQ)
  obtain ⟨t,ht,hp⟩ := mem_closure_iff_nhds.mp (hthin.regular_dense (Origin U s)) _ hnh
  apply fixed_pathConnected_of_regular_cell U s a Q P (flatInTorus U s) (flatInTorus_injective U s) sep
    (radialDirections_negative U s) _ hconn (subset_closure zQ) hw hclosed.isOpen_compl _ _ hthin
  · intro v hv; apply periods
    rw [lieExp_eq_mulInvariantExp]
    change expV U (leftInvariantDerivationEquivGroupLieAlgebra _ ((tangentCoords U).symm v.val)) = 1
    rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
    exact (congrArg (expV U) ((tangentCoords U).apply_symm_apply v.val)).trans hv
  · intro z hz; by_contra h; exact hz ⟨z,h,rfl⟩
  · obtain ⟨⟨k,w⟩,⟨_,hw'⟩,eq⟩ := ht
    exact ⟨(k,⟨w,subset_closure hw'⟩),eq.symm ▸ hp⟩

end CartanDetection.Helgason
