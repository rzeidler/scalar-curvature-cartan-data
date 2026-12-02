module
public import CartanDetection.Lib.OrbitMetric
public import TauCeti.Topology.Compactness.LocallyCompact
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.TopologicalMonoid

/-! Finite generation of the obstruction to compactness upstairs. Choose a relatively
compact open set U whose translates by the kernel cover the total group. The overlap
elements lie in a compact set in the discrete kernel. Translates indexed by the subgroup
they generate form a clopen set, hence cover the connected group. -/
@[expose] public section
noncomputable section
open Set TauCeti
open scoped Pointwise Manifold
namespace CartanDetection

theorem fg_cover_kernel {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
    [PreconnectedSpace G] [CompactSpace H] [T1Space H] (f : G →ₜ* H)
    (ho : IsOpenMap f) (hs : Function.Surjective f) [DiscreteTopology f.toMonoidHom.ker] :
    Group.FG f.toMonoidHom.ker := by
  let N := f.toMonoidHom.ker
  obtain ⟨C,hC,hcov⟩ := ho.exists_isCompact_subset_image isCompact_univ hs.range_eq.ge
  obtain ⟨K,hK,hCK⟩ := exists_compact_superset (hC.insert 1)
  let U := interior K
  have h1 : 1 ∈ U := hCK (mem_insert ..)
  have hU : ∀ g : G, ∃ n : N, ∃ u ∈ U, n.val*u = g := by
    intro g
    obtain ⟨u,hu,he⟩ := hcov (mem_univ (f g))
    exact ⟨⟨g*u⁻¹,by show f (g*u⁻¹) = 1; simp [he]⟩,u,hCK (mem_insert_of_mem _ hu),inv_mul_cancel_right ..⟩
  let S : Set N := Subtype.val ⁻¹' (K * K⁻¹)
  have hc : IsClosed (N : Set G) := isClosed_singleton.preimage f.continuous
  have hfin : S.Finite := (hc.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.mul hK.inv)).finite_of_discrete
  let L := Subgroup.closure S
  let region (s : Set N) : Set G := ⋃ n ∈ s, (fun x : G => n.val * x) '' U
  have op (s : Set N) : IsOpen (region s) := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    (Homeomorph.mulLeft _).isOpenMap _ isOpen_interior
  have mem (s : Set N) (x : G) : x ∈ region s ↔ ∃ n ∈ s, ∃ u ∈ U, n.val*u = x := by simp only [region,mem_iUnion,exists_prop,mem_image]
  have overlap {n m : N} {u v : G} (hu : u ∈ U) (hv : v ∈ U) (he : n.val*u = m.val*v) : m⁻¹*n ∈ L := by
    apply Subgroup.subset_closure
    change (m.val⁻¹*n.val) ∈ K * K⁻¹
    refine ⟨v,interior_subset hv,u⁻¹,inv_mem_inv.mpr (interior_subset hu),?_⟩
    rw [← mul_right_cancel_iff (a := u)]; simp [mul_assoc,he]
  have iff_mem (n : N) (u : G) (hu : u ∈ U) : n.val*u ∈ region L ↔ n ∈ L := by
    constructor
    · intro hx
      obtain ⟨m,hm,v,hv,he⟩ := (mem _ _).mp hx
      have h := L.mul_mem hm (overlap hu hv he.symm)
      simpa using h
    · intro hn; exact (mem _ _).mpr ⟨n,hn,u,hu,rfl⟩
  have hcomp : (region L)ᶜ = region (L : Set N)ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,u,hu,rfl⟩ := hU x
      exact (mem _ _).mpr ⟨n,fun hn => hx ((iff_mem _ _ hu).mpr hn),u,hu,rfl⟩
    · intro hx
      obtain ⟨n,hn,u,hu,rfl⟩ := (mem _ _).mp hx
      exact fun hr => hn ((iff_mem _ _ hu).mp hr)
  have full : region L = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp (hcomp ▸ op _),op _⟩
    ⟨_,(iff_mem 1 1 h1).mpr L.one_mem⟩
  exact Group.fg_iff.mpr ⟨S,top_unique (fun n _ => (iff_mem n 1 h1).mp (full ▸ mem_univ _)),hfin⟩

namespace SymmetricSpace
variable (X : SymmetricSpace)

/-- The fundamental group whose finiteness gives compactness upstairs is finitely generated. -/
theorem acting_piOne_fg : Group.FG (FundamentalGroup X.isomComponent 1) := by
  let p := X.inhabited.some
  let : ChartedSpace (X.E × X.stabilizerLieModel p) X.isomComponent := IsometryAtlas.charts X p
  let : LocallyCompactSpace (X.E × X.stabilizerLieModel p) := inferInstanceAs (LocallyCompactSpace (X.actingGroup p).E)
  let : LocallyCompactSpace X.liftedGroup := ChartedSpace.locallyCompactSpace (X.E × X.stabilizerLieModel p) _
  let f := TauCeti.UniversalCover.projHom (G := X.isomComponent)
  have hf : IsCoveringMap f := TauCeti.UniversalCover.isCoveringMap_projHom
  let : DiscreteTopology f.toMonoidHom.ker := UniversalCover.discreteTopology_ker_projHom
  have hs : Function.Surjective f := UniversalCover.coe_projHom (G := X.isomComponent) ▸ UniversalCover.proj_surjective
  let := fg_cover_kernel f hf.isOpenMap hs
  let e := UniversalCover.kerProjHomEquivFundamentalGroup (G := X.isomComponent)
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

/-- For this acting group, only the torsion assertion is still needed: a finitely
generated abelian torsion group is finite. -/
theorem liftedGroup_compact_iff_torsion :
    CompactSpace X.liftedGroup ↔ IsMulTorsion (FundamentalGroup X.isomComponent 1) := by
  rw [X.liftedGroup_compact_iff]
  let := X.acting_piOne_fg
  exact ⟨fun h => @isMulTorsion_of_finite _ _ h, CommGroup.finite_of_fg_isMulTorsion _⟩

end SymmetricSpace
end CartanDetection
