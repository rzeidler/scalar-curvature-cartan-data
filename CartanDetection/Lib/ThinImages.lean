module
public import CartanDetection.Lib.ChartAvoidance
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! A countable union of smooth images of codimension at least two is thin in
charts. The sources need not be compact, connected, or embedded. This lets the
polar wall calculation use the smaller angular quotient for each wall. -/
@[expose] public section
noncomputable section
namespace CartanDetection.Helgason
open Set Manifold Module
open scoped Manifold ContDiff Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Reindex countable families (including the empty family) by a subset of ℕ. -/
theorem thin_of_countable {ι : Type*} [Countable ι] {S : Set E} (n : ι → ℕ)
    (D : ∀ i, Set (Fin (n i) → ℝ)) (f : ∀ i, (Fin (n i) → ℝ) → E)
    (h : S ⊆ ⋃ i, f i '' D i) (hd : ∀ i, n i + 1 < finrank ℝ E ∧ DifferentiableOn ℝ (f i) (D i)) : Thin S := by
  classical
  let l := (Countable.exists_injective_nat ι).choose
  let e := Equiv.ofInjective l (Countable.exists_injective_nat ι).choose_spec
  refine ⟨Set.range l,n ∘ e.symm,fun i => D (e.symm i),fun i => f (e.symm i),?_,fun i => hd _⟩
  intro x hx; obtain ⟨i,hi⟩ := mem_iUnion.mp (h hx)
  exact mem_iUnion.mpr ⟨e i, by change x ∈ f (e.symm (e i)) '' D (e.symm (e i)); rw [e.symm_apply_apply]; exact hi⟩

theorem Thin.iUnion {ι : Type*} [Countable ι] {S : ι → Set E} (hs : ∀ i, Thin (S i)) : Thin (⋃ i, S i) := by
  classical
  choose J n D f h hf using hs
  apply thin_of_countable (ι := Σ i, J i) (fun t => n t.1 t.2) (fun t => D t.1 t.2) (fun t => f t.1 t.2) _ (fun t => hf _ _)
  intro x hx; obtain ⟨i,hi⟩ := mem_iUnion.mp hx; obtain ⟨j,hj⟩ := mem_iUnion.mp (h i hi)
  exact mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y]

theorem ThinInCharts.of_subset_iUnion {ι : Type*} [Countable ι] {S : ι → Set Y} {A : Set Y}
    (hh : A ⊆ ⋃ i, S i) (hs : ∀ i, ThinInCharts E (S i)) : ThinInCharts E A := by
  intro y
  apply (Thin.iUnion (fun i => hs i y)).mono
  rintro _ ⟨x,⟨he,hx⟩,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hh hx)
  exact mem_iUnion.mpr ⟨i,⟨x,⟨he,hi⟩,rfl⟩⟩

variable [IsManifold 𝓘(ℝ,E) ∞ Y]
/-- In target charts, smooth images are parametrized by countably many source
charts composed with a linear coordinate isomorphism from the source model. -/
theorem thinInCharts_range {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [SecondCountableTopology N]
    (f : N → Y) (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) (hd : finrank ℝ F + 1 < finrank ℝ E) : ThinInCharts E (range f) := by
  classical
  intro y
  obtain ⟨J,hJ,hcover⟩ := countable_cover_nhds fun x : N => chart_source_mem_nhds F x
  letI := hJ.to_subtype
  let d := finrank ℝ F
  let c := (finBasis ℝ F).equivFun.symm.toContinuousLinearEquiv
  let e := chartAt E y
  let j (i : J) := chartAt F i.val
  let D (i : J) := {v : Fin d → ℝ | c v ∈ (j i).target ∧ f ((j i).symm (c v)) ∈ e.source}
  let g (i : J) (v : Fin d → ℝ) := e (f ((j i).symm (c v)))
  refine thin_of_countable (fun _ : J => d) D g ?_ (fun i => ⟨hd,?_⟩)
  · rintro _ ⟨_,⟨hy,⟨p,rfl⟩⟩,rfl⟩
    obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp (show p ∈ ⋃ x ∈ J, (chartAt F x).source by rw [hcover]; trivial)
    let t : J := ⟨i,hi⟩
    refine mem_iUnion.mpr ⟨t,c.symm (j t p),?_,?_⟩
    · change _ ∈ _ ∧ _; simpa [j,t,hp] using And.intro ((chartAt F i).map_source hp) hy
    · simp [g,j,t,hp,OpenPartialHomeomorph.left_inv _ hp,e]
  · have h1 : ContMDiffOn 𝓘(ℝ,Fin d → ℝ) 𝓘(ℝ,F) ∞ c (D i) := c.contDiff.contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (j i).symm (j i).target := contMDiffOn_chart_symm
    have h3 := hf.comp_contMDiffOn (h2.comp h1 (fun _ hx => hx.1))
    have h4 : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source := contMDiffOn_chart
    have hs := h4.comp h3 (fun _ hx => hx.2)
    exact hs.contDiffOn.differentiableOn (by simp)

end CartanDetection.Helgason
