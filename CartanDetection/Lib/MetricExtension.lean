module
public import CartanDetection.Lib.MetricSpectrum

/-! Extend an isotropy-invariant positive metric on the negative eigenspace to
an invariant metric on the full symmetric Lie algebra. A positive baseline
handles even a zero-dimensional horizontal space; rescale on each distinct
spectral ideal, not once per eigenvector. -/
@[expose] public section
noncomputable section
namespace CartanDetection.MetricExtension
open Module Submodule LinearMap
variable {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant L)
    (S : L →ₗ⁅ℝ⁆ L) (inv : Function.Involutive S) (hS : ∀ x y, B (S x) (S y) = B x y)
    (C : LinearMap.BilinForm ℝ (pSpace S)) (cs : C.IsSymm) (cp : ∀ x, x ≠ 0 → 0 < C x x)
    (hc : ∀ k (hk : k ∈ plus S) (x y : pSpace S), C (isotropyDer S k hk x) y = -C x (isotropyDer S k hk y))

include hs hp hi inv hS cs cp hc in
theorem extend : ∃ F : LinearMap.BilinForm ℝ L, F.IsSymm ∧ (∀ x, x ≠ 0 → 0 < F x x) ∧ F.lieInvariant L ∧ F.restrict (pSpace S) = C := by
  classical
  let p := pSpace S
  let Bp := B.restrict p
  have hpp (x : p) (h : x ≠ 0) := hp x.val (fun e => h (Subtype.ext e))
  obtain ⟨b,a,ha⟩ := eigenbasis Bp C (show Bp.IsSymm from ⟨fun x y => hs.eq _ _⟩) hpp cs cp
  let D := Finset.univ.image a
  let A := insert (1:ℝ) D
  have hA : A.Nonempty := Finset.insert_nonempty ..
  let δ := A.min' hA
  have hδ : 0 < δ := by
    have h := A.min'_mem hA
    rcases Finset.mem_insert.mp h with e|h
    · change δ = 1 at e; rw [e]; norm_num
    · obtain ⟨i,_,h⟩ := Finset.mem_image.mp h; exact lt_of_lt_of_eq (ha i).2 h
  have hD (r) (hr : r ∈ D) : 0 ≤ r-δ := sub_nonneg.mpr (A.min'_le _ (Finset.mem_insert_of_mem hr))
  let T (r : ℝ) := (proj_eigenblock B hs hp hi S inv hS C cs hc r).choose
  have ht (r : ℝ) := (proj_eigenblock B hs hp hi S inv hS C cs hc r).choose_spec
  let F := δ • B + ∑ r ∈ D, (r-δ) • B.comp (T r) LinearMap.id
  have eval (x y : L) : F x y = δ * B x y + ∑ r ∈ D, (r-δ) * B (T r x) y := by
    simp [F,LinearMap.sum_apply,smul_eq_mul]
  refine ⟨F,⟨fun x y => ?_⟩,fun x hx => ?_,fun x y z => ?_,?_⟩
  · rw [eval,eval,hs.eq x y]; congr 1; apply Finset.sum_congr rfl; intro r _
    exact congrArg (_ * ·) (((ht r).2.1 x y).trans (hs.eq _ _))
  · rw [eval]; exact add_pos_of_pos_of_nonneg (mul_pos hδ (hp x hx)) (Finset.sum_nonneg fun r hr => mul_nonneg (hD r hr) ((ht r).2.2.1 x))
  · rw [eval,eval,hi x y z,neg_add_rev,← Finset.sum_neg_distrib,mul_neg,add_comm]; congr 1
    apply Finset.sum_congr rfl; intro r _; rw [(ht r).1,hi,mul_neg]
  · apply b.ext; intro i; ext y
    change F (b i).val y.val = C (b i) y
    rw [← comparison_spec Bp C hpp, (ha i).1, map_smul,LinearMap.smul_apply,smul_eq_mul,eval]
    have he (r : ℝ) : T r (b i).val = if a i = r then (b i).val else 0 := (ht r).2.2.2 (a i) _ (ha i).1
    simp_rw [he]; rw [Finset.sum_eq_single (a i)]
    · simp only [if_true]; change _ = a i * B (b i).val y.val; ring
    · intro r _ hr; simp [Ne.symm hr]
    · intro hn; exact (hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim

end CartanDetection.MetricExtension
