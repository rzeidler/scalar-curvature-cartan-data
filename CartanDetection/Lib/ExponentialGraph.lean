module
public import CartanDetection.GeometryBase
public import TauCeti.Geometry.Lie.Exponential.LocalInverse
public import TauCeti.Topology.Algebra.Group.Preconnected
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.Quotient

/-! Integrating operators on a compact simply connected Lie group via a graph
subgroup. If the paired exponentials belong to a subgroup of the product and
its vertical kernel is discrete, the first projection is a covering: the local
logarithm supplies the local section. The pointed lift gives an actual group
homomorphism, agreeing on every one-parameter subgroup, not just as germs. -/
@[expose] public section
noncomputable section
namespace CartanDetection.ExponentialGraph
open Function Set Filter Manifold TauCeti
open scoped Topology Manifold ContDiff

variable {A G : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (q : A →* G)

theorem covering_of_germ [PreconnectedSpace G] (hc : Continuous q) (hk : IsDiscrete (q.ker : Set A))
    (l : G → A) (hl : Tendsto l (𝓝 1) (𝓝 1)) (hq : ∀ᶠ x in 𝓝 1, q (l x) = x) : IsCoveringMap q := by
  have hopen : IsOpenMap q := IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr <| calc
    𝓝 1 = map (q ∘ l) (𝓝 1) := by rw [map_congr (show q ∘ l =ᶠ[𝓝 1] id from hq),map_id]
    _ ≤ map q (𝓝 1) := map_map.symm.trans_le (map_mono hl)
  have ho : IsOpenQuotientMap q := ⟨q.surjective_of_isOpenMap hopen,hc,hopen⟩
  exact (ho.isQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hk).isCoveringMap

theorem split_cover [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] (hc : IsCoveringMap q) :
    ∃ s : G →* A, Continuous s ∧ ∀ x, q (s x) = x := by
  obtain ⟨l,⟨hl,hq⟩,_⟩ := hc.existsUnique_continuousMap_lifts (ContinuousMap.id G) 1 1 (map_one q)
  have h (g : G) : q (l g) = g := congrFun hq g
  have hm (x y : G) : l (x*y) = l x * l y := by
    apply congrFun (f := fun z => l (x*z)) (g := fun z => l x * l z) _ y
    apply hc.eq_of_comp_eq (l.continuous.comp (continuous_const.mul continuous_id)) (continuous_const.mul l.continuous) _ 1
    · simp [hl]
    · ext z; simp [comp_apply,h]
  exact ⟨⟨⟨l,hl⟩,hm⟩,l.continuous,h⟩

variable (U : CompactLie) [SimplyConnectedSpace U.G] {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "𝔲" => LeftInvariantDerivation (model U.E) U.G

/-- First projection of the graph subgroup. -/
abbrev proj (S : Subgroup (U.G × K)) := (MonoidHom.fst U.G K).comp S.subtype

theorem integrate (S : Subgroup (U.G × K)) (s : 𝔲 → K) (hs : Continuous s) (h₀ : s 0 = 1)
    (hexp : ∀ x, (lieExp x,s x) ∈ S) (hk : IsDiscrete ((proj U S).ker : Set S)) :
    ∃ ρ : U.G →* K, Continuous ρ ∧ ∀ x : 𝔲, ρ (lieExp x) = s x := by
  let f (x : 𝔲) : S := ⟨_,hexp x⟩
  have hf : Continuous f := (contMDiff_lieExp.continuous.prodMk hs).subtype_mk _
  have h1 : f 0 = 1 := Subtype.ext (Prod.ext lieExp_zero h₀)
  let l (g : U.G) := f (lieLog (I := model U.E) g)
  have ht : Tendsto l (𝓝 1) (𝓝 1) := by
    rw [← h1]; exact hf.continuousAt.tendsto.comp (by simpa using (contMDiffAt_lieLog_one (I := model U.E) (G := U.G)).continuousAt.tendsto)
  have hc := covering_of_germ (proj U S) (continuous_fst.comp continuous_subtype_val) hk l ht
    (eventually_lieExp_lieLog (I := model U.E) (G := U.G))
  letI : LocallyPathConnectedSpace U.G := ChartedSpace.locallyPathConnectedSpace U.E U.G
  obtain ⟨l',hl',hsect⟩ := split_cover (proj U S) hc
  have eq := hc.eq_of_comp_eq (hl'.comp contMDiff_lieExp.continuous) hf (funext fun x => hsect (lieExp x)) 0
    (by simp [h1])
  exact ⟨(MonoidHom.snd _ _).comp (S.subtype.comp l'),continuous_snd.comp (continuous_subtype_val.comp hl'),fun x => congrArg (fun z : S => z.val.2) (congrFun eq x)⟩

end CartanDetection.ExponentialGraph
