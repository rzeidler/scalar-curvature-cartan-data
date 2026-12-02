module
public import CartanDetection.Lib.PolarInjective
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.IsManifold.Prod
public import CartanDetection.Lib.RegularBox
public import CartanDetection.Lib.PolarDimension

/-! Connectedness of the full fixed subgroup of an involution. Invariance of domain
turns off-wall local injectivity into local invertibility; on the off-wall
locus the restriction to the closed radial box does not change the germ. -/
@[expose] public section
noncomputable section
namespace CartanDetection.Helgason
open Manifold TauCeti TauCeti.Lie Set Filter Topology
open scoped Manifold ContDiff Topology
variable (U : CompactLie) [SimplyConnectedSpace U.G]
    (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "α" => radialDirections U s
local notation "P" => ToralSystemData.pairing (ordinaryRoots U s)

private theorem local_on_interior_range {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : IsEmbedding f) {O : Set B} (ho : IsOpen O) (hO : O ⊆ range f) : IsLocalHomeomorphOn f (f ⁻¹' O) := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro a ha; refine ⟨f ⁻¹' O,(ho.preimage hf.continuous).mem_nhds ha,⟨hf.comp IsEmbedding.subtypeVal,?_⟩⟩
  change IsOpen (range (fun a : f ⁻¹' O => f a.val))
  rw [show range (fun a : f ⁻¹' O => f a.val) = O from by
    ext y; constructor
    · rintro ⟨a,rfl⟩; exact a.prop
    · intro hy; obtain ⟨a,rfl⟩ := hO hy; exact ⟨⟨a,hy⟩,rfl⟩]
  exact ho

private theorem polar_dimension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : EmbeddedLieSubgroupData (model U.E) (fixed U s) E) (inv : Function.Involutive s) :
    letI := d.chartedSpace; letI := d.lieGroup
    Module.finrank ℝ (Subgroup.QuotientModelSpace (model E) (angularKernel U s α) × α) = Module.finrank ℝ (QuotientModel U s) := by
  let := d.chartedSpace; let := d.lieGroup
  have he := (Submodule.equivMapOfInjective _ (tangentCoords U).injective (radialSpace U s)).finrank_eq
  exact (Module.finrank_prod ..).trans ((congrArg₂ (· + ·)
    (congrArg (fun M : Subgroup (fixed U s) => Module.finrank ℝ (Subgroup.QuotientModelSpace (model E) M)) (angularKernel_eq U s)) he.symm).trans
      ((angular_dim_add_flat U s d).trans (quotient_dim_eq_negative U s inv).symm))

/-- The unrestricted polar map is a local homeomorphism at every off-wall parameter. -/
theorem offWall_local (inv : Function.Involutive s) : IsLocalHomeomorphOn (polar U s α) {z | OffWalls U s z.2} := by
  let d := fixedData U s
  letI : ChartedSpace (fixedModel U s) (fixed U s) := d.chartedSpace
  letI : LieGroup (model (fixedModel U s)) ∞ (fixed U s) := d.lieGroup
  let M := angularKernel U s α
  have hc : IsClosed (M : Set (fixed U s)) := (isClosed_centralizer _).preimage continuous_subtype_val
  let F := Subgroup.QuotientModelSpace (model (fixedModel U s)) M
  letI : ChartedSpace F (Angular U s α) := Subgroup.quotientChartedSpaceOfIsClosed _ hc
  letI : ChartedSpace (F × α) (Angular U s α × α) := chartedSpaceProd F α _ _
  letI : ChartedSpace (QuotientModel U s) (U.G ⧸ fixed U s) := Subgroup.quotientChartedSpaceOfIsClosed _ (fixedClosed U s)
  have hd : Module.finrank ℝ (F × α) = Module.finrank ℝ (QuotientModel U s) := polar_dimension U s d inv
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  rintro ⟨g,x⟩ hx; obtain ⟨V,hV,hi⟩ := polar_locally_inj U s g x hx
  exact ⟨interior V,isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV),
    isOpen_interior.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (polar U s α).continuous.continuousOn (hi.mono interior_subset) hd⟩

/-- The fixed group of a smooth involution of a compact simply connected Lie group is path connected. -/
theorem fixed_pathConnected (inv : Function.Involutive s) : PathConnectedSpace (fixed U s) := by
  let Q := rootBox U s P
  let f (z : Angular U s α × closure Q) : Angular U s α × α := (z.1,z.2.val)
  have hi : IsEmbedding f := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have ho := local_on_interior_range f hi (O := univ ×ˢ Q) (isOpen_univ.prod (rootBox_open U s P)) (by rintro ⟨g,x⟩ ⟨_,hx⟩; exact ⟨(g,⟨x,subset_closure hx⟩),rfl⟩)
  apply fixed_pathConnected_of_offWall_local U s inv
  exact (offWall_local U s inv).comp (ho.mono (fun z hz => ⟨trivial,mem_box_of_offWalls U s z.2.prop hz⟩)) (fun _ h => h)

end CartanDetection.Helgason
