module
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import CartanDetection.Lib.TorusProjection
public import Mathlib.Algebra.Order.Star.Real

/-! Linear algebra for the Jacobian of the twisted Weyl map (Lemma 3.13): the adjoint action of
a compact connected group has determinant one, and the left-trivialized differential
`1 - Ad(t) dσ pr_𝔪` has nonnegative determinant, positive at a square generator. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
namespace CartanDetection

/-- For a contraction `C` of a positive definite form, `det (1 - C) ≥ 0`. -/
theorem det_one_sub_nonneg_of_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E)
    (hB : ∀ v ≠ 0, 0 < B v v) (C : E →L[ℝ] E) (hC : ∀ v, B (C v) (C v) ≤ B v v) :
    0 ≤ (1 - C).det := by
  let f (r : ℝ) := (1 - r • C).det
  have hf : Continuous f := ContinuousLinearMap.continuous_det.comp
    (continuous_const.sub (continuous_id.smul continuous_const))
  have hf0 : f 0 = 1 := by simp [f, ContinuousLinearMap.det]
  have hf1 : f 1 = (1 - C).det := by simp [f]
  by_contra! hn
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) by rw [hf1, hf0]; exact ⟨hn.le, zero_le_one⟩)
  have hr1 : r ≠ 1 := fun e => hn.ne (by simpa [e, hf1] using hz)
  have hk := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  change v - r • C v = 0 at hv
  have eqv := sub_eq_zero.mp hv
  have h := congrArg (fun w => B w w) eqv
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hr' := hr.2.lt_of_ne hr1
  have hpos := hB v hv0
  have hc := hC v
  have h2 : r * (r * B (C v) (C v)) ≤ r * (r * B v v) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hr.1) hr.1
  nlinarith [mul_pos (sub_pos.mpr hr') (mul_pos (by linarith [hr.1] : 0 < 1+r) hpos)]

/-! ### The determinant of the adjoint action -/

section Adjoint
variable (U : CompactLie)

theorem adG_eq_adjoint (g : U.G) :
    adG U g = (adjointContinuousLinearMap (I := model U.E) g : U.E →L[ℝ] U.E) := by
  apply ContinuousLinearMap.ext
  intro v
  exact ((adjointContinuousLinearMap_apply g v).trans (DFunLike.congr_fun (mfderiv_congr
    (I := model U.E) (I' := model U.E)
    (funext (conjDiffeomorph_apply (I := model U.E) (n := 1) g))) v)).symm

theorem adG_one : adG U 1 = ContinuousLinearMap.id ℝ U.E := by
  rw [adG_eq_adjoint, adjointContinuousLinearMap_one]
  rfl

theorem adG_mul (g h : U.G) : adG U (g * h) = (adG U g).comp (adG U h) := by
  rw [adG_eq_adjoint, adG_eq_adjoint, adG_eq_adjoint, adjointContinuousLinearMap_mul]
  rfl

theorem continuous_adG : Continuous (adG U) := by
  have h := (contMDiff_adjointContinuousLinearMap (I := model U.E) (G := U.G)).continuous
  have he : adG U = fun g : U.G =>
      (show U.E →L[ℝ] U.E from adjointContinuousLinearMap (I := model U.E) g) :=
    funext (adG_eq_adjoint U)
  rw [he]
  exact h

/-- The determinant of the adjoint action, as a homomorphism. -/
def adDet : U.G →* ℝ where
  toFun g := (adG U g).det
  map_one' := by
    rw [adG_one]
    exact LinearMap.det_id
  map_mul' g h := by
    rw [adG_mul]
    exact LinearMap.det_comp _ _

theorem continuous_adDet : Continuous (adDet U) :=
  ContinuousLinearMap.continuous_det.comp (continuous_adG U)

theorem adDet_le_one (g : U.G) : adDet U g ≤ 1 := by
  by_contra! h
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := U.G))
    (continuous_adDet U).continuousOn
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually_gt_atTop
    (adDet U x)).exists
  have h1 : adDet U (g ^ n) ≤ adDet U x := hx (Set.mem_univ _)
  rw [map_pow] at h1
  exact (lt_irrefl _ (hn.trans_le h1))

/-- The adjoint action of a compact connected Lie group is unimodular. -/
theorem adDet_eq_one [ConnectedSpace U.G] (g : U.G) : adDet U g = 1 := by
  have hne (h : U.G) : adDet U h ≠ 0 := by
    intro h0
    have := map_mul (adDet U) h h⁻¹
    rw [mul_inv_cancel, map_one, h0, zero_mul] at this
    exact one_ne_zero this
  have hpos (h : U.G) : 0 < adDet U h := by
    by_contra! hn
    have hi := isPreconnected_univ.intermediate_value (Set.mem_univ h) (Set.mem_univ (1 : U.G))
      (continuous_adDet U).continuousOn
    obtain ⟨y, -, hy⟩ := hi (show (0 : ℝ) ∈ Set.Icc (adDet U h) (adDet U 1) by
      rw [map_one]; exact ⟨hn, zero_le_one⟩)
    exact hne y hy
  refine le_antisymm (adDet_le_one U g) ?_
  have h1 := adDet_le_one U g⁻¹
  have h2 := map_mul (adDet U) g g⁻¹
  rw [mul_inv_cancel, map_one] at h2
  nlinarith [hpos g, hpos g⁻¹]

theorem det_adG [ConnectedSpace U.G] (g : U.G) : (adG U g).det = 1 := adDet_eq_one U g

end Adjoint

/-! ### The transverse block -/

variable {X : SymmetricSpace} (P : Presentation X)

theorem B_prT_prM (x y : P.group.E) : WeylBlock.metric P (prT P x) (prM P y) = 0 :=
  (sub_prT_mem P y) (prT P x) (prT_mem P x)

theorem prT_add_prM (v : P.group.E) : prT P v + prM P v = v := by
  rw [prM_apply]; abel

theorem prM_mem (v : P.group.E) : prM P v ∈ WeylBlock.normal P := sub_prT_mem P v

theorem B_decomp (v : P.group.E) :
    WeylBlock.metric P v v = WeylBlock.metric P (prT P v) (prT P v) +
      WeylBlock.metric P (prM P v) (prM P v) := by
  have h := congrArg (fun w : P.group.E => WeylBlock.metric P w w) (prT_add_prM P v)
  simp only [map_add, LinearMap.add_apply] at h
  have hs : WeylBlock.metric P (prM P v) (prT P v) = WeylBlock.metric P (prT P v) (prM P v) :=
    P.symmB _ _
  rw [B_prT_prM, hs, B_prT_prM] at h
  linarith

theorem metric_pos (v : P.group.E) (hv : v ≠ 0) : 0 < WeylBlock.metric P v v := P.posB v hv

theorem metric_nonneg (v : P.group.E) : 0 ≤ WeylBlock.metric P v v := by
  by_cases h0 : v = 0
  · rw [h0, map_zero]
  · exact (metric_pos P v h0).le

/-- The operator `Ad(t) dσ pr_𝔪`. -/
def twistC (t : TK P) : P.group.E →L[ℝ] P.group.E := (WeylBlock.A P t).comp (prM P)

theorem twistC_apply (t : TK P) (v : P.group.E) : twistC P t v = WeylBlock.A P t (prM P v) := rfl

theorem metric_A (t : TK P) (v w : P.group.E) :
    WeylBlock.metric P (WeylBlock.A P t v) (WeylBlock.A P t w) = WeylBlock.metric P v w :=
  WeylBlock.isometry P t v w

theorem twistC_contraction (t : TK P) (v : P.group.E) :
    WeylBlock.metric P (twistC P t v) (twistC P t v) ≤ WeylBlock.metric P v v := by
  rw [twistC_apply, metric_A, B_decomp P v]
  have h := metric_nonneg P (prT P v)
  linarith

/-- The Jacobian of the twisted Weyl map is nonnegative. -/
theorem twistDet_nonneg (t : TK P) : 0 ≤ (1 - twistC P t).det :=
  det_one_sub_nonneg_of_contraction (WeylBlock.metric P) (metric_pos P) _
    (twistC_contraction P t)

/-- The Jacobian of the twisted Weyl map is positive at a square generator. -/
theorem twistDet_pos : ∃ t : TK P, 0 < (1 - twistC P t).det := by
  obtain ⟨t, ht⟩ := WeylBlock.exists_pos P
  refine ⟨t, (twistDet_nonneg P t).lt_of_ne' ?_⟩
  intro h
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
  change v - twistC P t v = 0 at hv
  have eqv : v = WeylBlock.A P t (prM P v) := sub_eq_zero.mp hv
  have h1 : WeylBlock.metric P v v = WeylBlock.metric P (prM P v) (prM P v) :=
    (congrArg (fun w : P.group.E => WeylBlock.metric P w w) eqv).trans (metric_A P t _ _)
  have h2 := B_decomp P v
  have hT : prT P v = 0 := by
    by_contra h0
    have := metric_pos P _ h0
    linarith
  have hM : prM P v = v := by
    have := prT_add_prM P v
    rw [hT, zero_add] at this
    exact this
  rw [hM] at eqv
  have hn : v ∈ WeylBlock.normal P := hM ▸ prM_mem P v
  have hk : (⟨v, hn⟩ : WeylBlock.normal P) ∈
      LinearMap.ker ((1 - WeylBlock.normalAction P t : WeylBlock.normal P →L[ℝ] _) :
        WeylBlock.normal P →ₗ[ℝ] WeylBlock.normal P) := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change v - WeylBlock.A P t v = 0
    exact sub_eq_zero.mpr eqv
  have hb : LinearMap.ker ((1 - WeylBlock.normalAction P t : WeylBlock.normal P →L[ℝ] _) :
      WeylBlock.normal P →ₗ[ℝ] WeylBlock.normal P) = ⊥ := by
    by_contra hb
    exact ht.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hb)
  rw [hb] at hk
  exact hv0 (congrArg Subtype.val ((Submodule.mem_bot ℝ).mp hk))

end CartanDetection
