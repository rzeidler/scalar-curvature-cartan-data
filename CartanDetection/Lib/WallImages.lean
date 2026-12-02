module
public import CartanDetection.Lib.AngularQuotient
public import CartanDetection.Lib.ThinImages
public import TauCeti.Geometry.Manifold.Submersion.Descent
import TauCeti.Geometry.Manifold.IsManifold.Prod
public import CartanDetection.Lib.PolarCriterion

/-! The image of a polar wall factors smoothly through its own angular
quotient. The factorization uses centralization of the *doubled* exponential,
not centralization of the original radial point. -/
@[expose] public section
noncomputable section
namespace CartanDetection.Helgason
open Manifold Set TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff Topology
section Descent
variable {G E F N Y : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E G] [LieGroup (model E) ∞ G]
    [CompactSpace G] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [TopologicalSpace Y] [ChartedSpace N Y]
    [IsManifold (model N) ∞ Y]

/-- A family constant on right multiplication by S descends to `(G/S) × F`.
The dimension count concerns this smaller source, not the original group. -/
theorem thin_orbit_image (S : Subgroup G) (hS : IsClosed (S : Set G)) (f : G × F → Y)
    (hf : ContMDiff ((model E).prod (model F)) (model N) ∞ f)
    (hi : ∀ (g : G) (s : S) (v : F), f (g*s.val,v) = f (g,v))
    (hd : finrank ℝ (Subgroup.QuotientModelSpace (model E) S) + finrank ℝ F + 1 < finrank ℝ N) :
    ThinInCharts N (range f) := by
  let A := Subgroup.QuotientModelSpace (model E) S
  letI : ChartedSpace A (G ⧸ S) := Subgroup.quotientChartedSpaceOfIsClosed (model E) hS
  letI : IsManifold (model A) ∞ (G ⧸ S) := Subgroup.isManifold_quotientOfIsClosed (I := model E) hS
  let φ (p : (G ⧸ S) × F) := f (p.1.out,p.2)
  have he (g : G) (v : F) : φ (g,v) = f (g,v) := by
    obtain ⟨m,hm⟩ := QuotientGroup.mk_out_eq_mul S g
    change f ((QuotientGroup.mk g : G ⧸ S).out,v) = _
    rw [hm,hi]
  have hπ := Subgroup.isSubmersion_quotientMk (I := model E) hS
  have hφ : ContMDiff ((model A).prod (model F)) (model N) ∞ φ :=
    ((hπ.prodMap Manifold.IsSubmersion.id).contMDiff_comp_iff
      (QuotientGroup.mk_surjective.prodMap Function.surjective_id) le_rfl).mp (by
        convert hf using 1; exact funext fun p => he p.1 p.2)
  have heq : range f = range φ := by
    apply le_antisymm
    · rintro _ ⟨⟨g,v⟩,rfl⟩; exact ⟨(g,v),he g v⟩
    · rintro _ ⟨p,rfl⟩; exact ⟨_,rfl⟩
  letI : SecondCountableTopology (G ⧸ S) := ChartedSpace.secondCountable_of_sigmaCompact A _
  rw [heq]
  letI := chartedSpaceProd A F (G ⧸ S) F
  letI : IsManifold (model (A × F)) ∞ ((G ⧸ S) × F) := isManifold_chartedSpaceProd
  rw [← modelWithCornersSelf_prod] at hφ
  exact thinInCharts_range φ hφ (by simpa [finrank_prod,A] using hd)
end Descent
variable (U : CompactLie) (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "L" => LeftInvariantDerivation (model U.E) U.G

/-- The Cartan test for equality in the quotient by the full fixed group. -/
theorem coset_eq_iff (g h : U.G) : (g : U.G ⧸ fixed U s) = h ↔ g * (s g)⁻¹ = h * (s h)⁻¹ := by
  rw [QuotientGroup.eq]
  change s (g⁻¹*h) = g⁻¹*h ↔ _
  rw [map_mul,map_inv]; constructor
  · intro e; calc
      g * (s g)⁻¹ = g * ((s g)⁻¹*s h) * (s h)⁻¹ := by group
      _ = _ := by rw [e]; group
  · intro e; calc
      (s g)⁻¹*s h = g⁻¹ * (g * (s g)⁻¹) * s h := by group
      _ = _ := by rw [e]; group

/-- Restricting to a wall kills the bigger stabilizer. -/
theorem polar_constant_on_wall (x : L) (hx : lieMap s x = -x) (k m : fixed U s)
    (hc : Commute m.val (lieExp ((2 : ℝ) • x))) :
    (QuotientGroup.mk ((k*m).val * lieExp x) : U.G ⧸ fixed U s) = QuotientGroup.mk (k.val * lieExp x) := by
  have hσ : s (lieExp x) = (lieExp x)⁻¹ := by rw [map_lieExp,hx,lieExp_neg]
  have h2 : lieExp ((2 : ℝ) • x) = lieExp x * lieExp x := by
    simpa only [one_add_one_eq_two,one_smul] using lieExp_add_smul x 1 1
  rw [h2] at hc
  apply (coset_eq_iff U s _ _).mpr
  rw [Subgroup.coe_mul,map_mul,map_mul,map_mul,hσ,show s k.val = k.val from k.prop,show s m.val = m.val from m.prop]
  calc
    _ = k.val * (m.val * (lieExp x * lieExp x)) * m.val⁻¹ * k.val⁻¹ := by group
    _ = _ := by rw [hc.eq]; group

/-- Smooth affine families of negative Lie elements on a polar wall have thin
image whenever the dimension of the wall plus its reduced angular quotient
is at most the target dimension minus two. -/
theorem thin_polar_wall {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (a : F → L) (hsm : ContDiff ℝ ∞ a) (hn : ∀ v, lieMap s (a v) = -a v)
    (Z : Subgroup (fixed U s)) (hZ : IsClosed (Z : Set (fixed U s)))
    (hcomm : ∀ (m : Z) v, Commute m.val.val (lieExp ((2 : ℝ) • a v)))
    (hd : letI := (fixedData U s).chartedSpace; letI := (fixedData U s).lieGroup
          finrank ℝ (Subgroup.QuotientModelSpace (model (fixedModel U s)) Z) + finrank ℝ F + 1 < finrank ℝ (QuotientModel U s)) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (model U.E) (fixedClosed U s)
    ThinInCharts (QuotientModel U s) (range (fun p : fixed U s × F =>
      (QuotientGroup.mk (p.1.val * lieExp (a p.2)) : U.G ⧸ fixed U s))) := by
  let d := fixedData U s
  let := d.chartedSpace; let := d.lieGroup
  let := Subgroup.quotientChartedSpaceOfIsClosed (model U.E) (fixedClosed U s)
  let := Subgroup.isManifold_quotientOfIsClosed (I := model U.E) (fixedClosed U s)
  exact thin_orbit_image (E := fixedModel U s) Z hZ _
    ((Subgroup.contMDiff_quotientMk (I := model U.E) (fixedClosed U s)).comp
      ((d.contMDiff_subtypeVal.comp contMDiff_fst).mul ((contMDiff_lieExp.comp hsm.contMDiff).comp contMDiff_snd)))
    (fun k m v => polar_constant_on_wall U s _ (hn v) k m.val (hcomm m v)) hd

end CartanDetection.Helgason
