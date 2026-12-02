module
public import TauCeti.Analysis.Calculus.Sard.LowDimension
public import Mathlib.Analysis.Convex.PathConnected

/-! Local path avoidance of codimension-two walls in manifold charts. The
walls need not be embedded: countably many differentiable parameterizations
on subsets suffice. This is the shape of the wall images in the polar map. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Module AffineMap
namespace CartanDetection.Helgason
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local parameterization hypothesis for a singular set, using domains of
codimension at least two. The set may contain multiple intersecting strata. -/
def Thin (S : Set E) : Prop := ∃ (J : Set ℕ) (n : J → ℕ) (D : ∀ i, Set (Fin (n i) → ℝ))
    (f : ∀ i, (Fin (n i) → ℝ) → E), S ⊆ ⋃ i, f i '' D i ∧
      ∀ i, n i + 1 < finrank ℝ E ∧ DifferentiableOn ℝ (f i) (D i)

omit [FiniteDimensional ℝ E] in
theorem Thin.mono {S T : Set E} (h : Thin T) (sub : S ⊆ T) : Thin S := by
  obtain ⟨J,n,D,f,hT,hf⟩ := h
  exact ⟨J,n,D,f,sub.trans hT,hf⟩

/-- All vertices whose line from `a` meets the singular set away from `a`
are in the cone. Because of the extra real parameter its dimension estimate
uses codimension *two*, not just Haar nullity of the singular set. -/
def cone (a : E) (S : Set E) := {z | ∃ y ∈ S, ∃ r : ℝ, z = r • (y-a) + a}

omit [FiniteDimensional ℝ E] in
theorem Thin.null_cone {S : Set E} (h : Thin S) (a : E) [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] : μ (cone a S) = 0 := by
  obtain ⟨J,n,D,f,hs,hD⟩ := h
  let F (i : J) (p : ℝ × (Fin (n i) → ℝ)) := p.1 • (f i p.2-a) + a
  have hnull (i : J) : μ (F i '' (univ ×ˢ D i)) = 0 := by
    apply DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank μ
    · have hmap : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ D i) (D i) := fun _ hp => hp.2
      have hcomp := (hD i).2.comp differentiable_snd.differentiableOn hmap
      exact (differentiable_fst.differentiableOn.smul (hcomp.sub (differentiableOn_const a))).add
        (differentiableOn_const a)
    · simpa [finrank_prod,add_comm] using (hD i).1
  apply measure_mono_null _ (measure_iUnion_null hnull)
  rintro z ⟨y,hy,r,rfl⟩
  obtain ⟨i,v,hv,rfl⟩ := mem_iUnion.mp (hs hy)
  exact mem_iUnion.mpr ⟨i,(r,v),⟨mem_univ _,hv⟩,rfl⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem not_mem_of_null {U N : Set E} (ho : IsOpen U) (hn : U.Nonempty)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (h : μ N = 0) :
    ∃ p ∈ U, p ∉ N := by
  by_contra! he
  exact (ho.measure_pos μ hn).ne' (measure_mono_null he h)

omit [FiniteDimensional ℝ E] in
private theorem regular_segment {x p : E} {S : Set E} (hp : p ∉ cone x S) (t : unitInterval)
    (ht : t.val ≠ 0) : Path.segment x p t ∉ S := by
  intro hs
  apply hp
  refine ⟨_,hs,t.val⁻¹,?_⟩
  simp [Path.segment_apply,lineMap_apply_module',smul_smul,ht]

/-- A path starting even on a wall can enter the complement immediately. -/
theorem Thin.accessible {S U : Set E} (h : Thin S) (ho : IsOpen U) (hc : Convex ℝ U)
    {x : E} (hx : x ∈ U) : ∃ p, ∃ γ : Path x p, (∀ t, γ t ∈ U) ∧
      ∀ t : unitInterval, 0 < t.val → γ t ∉ S := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ := (Module.finBasis ℝ E).addHaar
  obtain ⟨p,hp,hn⟩ := not_mem_of_null ho ⟨_,hx⟩ μ (h.null_cone x μ)
  exact ⟨p,Path.segment x p, fun t => hc.segment_subset hx hp
    (Path.range_segment x p ▸ mem_range_self t),fun t ht => regular_segment hn t ht.ne'⟩

/-- Every nonempty open convex patch stays path connected after deleting
such a wall set, by a two-segment path through a common generic vertex. -/
theorem Thin.pathConnected_sdiff {S U : Set E} (h : Thin S) (ho : IsOpen U) (hn : U.Nonempty)
    (hc : Convex ℝ U) : IsPathConnected (U \ S) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ := (Module.finBasis ℝ E).addHaar
  have hsub (a : E) : S ⊆ cone a S := fun y hy => ⟨y,hy,1,by simp⟩
  obtain ⟨a,ha,han⟩ := not_mem_of_null ho hn μ (h.null_cone 0 μ)
  refine ⟨a,⟨ha,fun hs => han (hsub _ hs)⟩,?_⟩
  intro b hb
  obtain ⟨p,hp,hnp⟩ := not_mem_of_null ho hn μ
    (measure_union_null (h.null_cone a μ) (h.null_cone b μ))
  have join (x : E) (hx : x ∈ U \ S) (hnx : p ∉ cone x S) : JoinedIn (U \ S) x p := by
    refine ⟨Path.segment x p, fun t => ⟨hc.segment_subset hx.1 hp
      (Path.range_segment x p ▸ mem_range_self t),?_⟩⟩
    by_cases ht : t.val = 0
    · simpa [Path.segment_apply,ht] using hx.2
    · exact regular_segment hnx t ht
  exact (join a ⟨ha,fun hs => han (hsub _ hs)⟩ (fun h => hnp (Or.inl h))).trans
    (join b hb (fun h => hnp (Or.inr h))).symm

end CartanDetection.Helgason
