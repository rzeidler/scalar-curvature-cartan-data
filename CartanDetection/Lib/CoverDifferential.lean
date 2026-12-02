module
import TauCeti.Geometry.Manifold.ConstantRank
public import CartanDetection.GeometryBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Injectivity of the identity differential for a Lie homomorphism with isolated kernel. -/

@[expose] public section
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace CartanDetection

private def leftTranslation (H : CompactLie) (a : H.G) :
    H.G ≃ₘ⟮model H.E, model H.E⟯ H.G where
  toEquiv := Equiv.mulLeft a
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

/-- The rank of a Lie homomorphism is translation invariant. In constant-rank coordinates
an isolated point of the identity fibre therefore forces the linear kernel to be zero. -/
theorem injective_mfderiv_one {H G : CompactLie} (q : H.G →* G.G)
    (hq : ContMDiff (model H.E) (model G.E) ∞ q)
    {U : Set H.G} (ho : IsOpen U) (hu : 1 ∈ U) (hi : ∀ x ∈ U, q x = 1 → x = 1) :
    Function.Injective (mfderiv (model H.E) (model G.E) q 1) := by
  let I := model H.E
  let J := model G.E
  have hr (y : H.G) : TauCeti.mfderivRank I J q y = TauCeti.mfderivRank I J q 1 := by
    have he : q ∘ leftTranslation H y = leftTranslation G (q y) ∘ q :=
      funext (map_mul q y)
    have h := (leftTranslation H y).mfderivRank_comp_diffeomorph
      (I := I) (J := J) (by simp) q 1
    rw [he, Diffeomorph.mfderivRank_diffeomorph_comp _ (by simp)] at h
    change _ = TauCeti.mfderivRank I J q (y * 1) at h
    simpa only [mul_one] using h.symm
  obtain ⟨φ, h1, hU, h0, -, -, hker⟩ :=
    hq.contMDiffOn.exists_openPartialHomeomorph_apply_eq_iff_mem_ker ho hu (by simp)
      (fun y _ => (hr y).le)
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  have hopen : φ.target ∈ 𝓝 (0 : H.E) := φ.open_target.mem_nhds (h0 ▸ φ.map_source h1)
  let e := tangentSpaceCastModel I (1 : H.G)
  let w : H.E := e v
  have ht : Tendsto (fun t : ℝ => t • w) (𝓝[≠] 0) (𝓝 (0 : H.E)) := by
    have hc : Continuous (fun t : ℝ => t • w) := continuous_id.smul continuous_const
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht0, htφ⟩ := (hne.and (ht.eventually hopen)).exists
  let x := φ.symm (t • w)
  have hx := φ.map_target htφ
  have he : φ x = t • w := φ.right_inv htφ
  have hx1 : x = 1 := hi x (hU hx) (by
    rw [← map_one q, hker x hx, he]
    change mfderiv I J q 1 (e.symm (t • e v)) = 0
    rw [map_smul, e.symm_apply_apply, map_smul, hv, smul_zero])
  have hz : t • w = 0 := he.symm.trans (by rw [hx1, h0])
  exact e.injective (((smul_eq_zero.mp hz).resolve_left ht0).trans e.map_zero.symm)

end CartanDetection
