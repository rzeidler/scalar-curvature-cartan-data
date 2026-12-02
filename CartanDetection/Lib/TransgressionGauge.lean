module
public import CartanDetection.Lib.Transgression
public import CartanDetection.Lib.OddChernCalculus
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed

/-! Gauge independence of the transgression: for a gauge transformation `γ` and a connection
`η`, the transgression along the straight path from `η` to `γ·η` differs from the one along the
straight path from `0` to `γ·0 = γ⁻¹dγ` by an exact form. The proof transgresses once more along
the path `s ↦ sη` and uses gauge invariance of the Chern–Weil traces. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum Set
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### Function multiples of one-forms -/

/-- The product `f · φ` of an endomorphism-valued function and a one-form. -/
def fmul (f : EndMap I M V) (φ : SmoothForm I M (V →L[ℂ] V) 1) : SmoothForm I M (V →L[ℂ] V) 1 :=
  LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M (V →L[ℂ] V) q)
    (show 0 + 1 = 1 by omega)
    (SmoothForm.wedgeWith (mulR (V := V)) (SmoothForm.ofFunction f) φ)

theorem conn_fmul (f : EndMap I M V) (φ : SmoothForm I M (V →L[ℂ] V) 1) :
    conn (fmul f φ) = gaugeElt f * conn φ := by
  change hom 1 (fmul f φ) = hom 0 (SmoothForm.ofFunction f) * hom 1 φ
  rw [fmul, hom_cast, hom_mul_hom]

theorem conn_injective {φ ψ : SmoothForm I M (V →L[ℂ] V) 1} (h : conn φ = conn ψ) : φ = ψ :=
  DirectSum.of_injective (β := EndForms I M V) 1 h

theorem conn_add (φ ψ : SmoothForm I M (V →L[ℂ] V) 1) : conn (φ + ψ) = conn φ + conn ψ :=
  hom_add 1 φ ψ

theorem conn_zero : conn (0 : SmoothForm I M (V →L[ℂ] V) 1) = 0 := hom_zero 1

theorem gaugeElt_of_zero (f : EndMap I M V) (h : ∀ x, f x = 0) : gaugeElt f = 0 := by
  have : SmoothForm.ofFunction f = 0 := by
    apply Subtype.ext
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [ofFunction_apply', h]
    rfl
  change hom 0 (SmoothForm.ofFunction f) = 0
  rw [this, hom_zero]

theorem gaugeElt_of_one (f : EndMap I M V) (h : ∀ x, f x = 1) : gaugeElt f = 1 := by
  have : SmoothForm.ofFunction f = oneForm := by
    apply Subtype.ext
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [ofFunction_apply', h, oneForm_apply]
  change hom 0 (SmoothForm.ofFunction f) = 1
  rw [this]
  rfl

/-! ### Pullbacks in the total ring -/

section Pull
variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
variable (f : M' → M) (hf : ContMDiff I' I ∞ f)

theorem pullAlg_conn (η : SmoothForm I M (V →L[ℂ] V) 1) :
    pullAlg f hf (conn η) = conn (SmoothForm.mpullback f hf η) := pullAlg_hom f hf 1 η

theorem pullAlg_gaugeElt (γ : EndMap I M V) :
    pullAlg f hf (gaugeElt γ) = gaugeElt (EndMap.comp f hf γ) := by
  change pullAlg f hf (hom 0 (SmoothForm.ofFunction γ)) = hom 0 _
  rw [pullAlg_hom, mpullback_ofFunction]

theorem mpullback_fmul (g : EndMap I M V) (φ : SmoothForm I M (V →L[ℂ] V) 1) :
    SmoothForm.mpullback f hf (fmul g φ) =
      fmul (EndMap.comp f hf g) (SmoothForm.mpullback f hf φ) := by
  apply conn_injective
  rw [← pullAlg_conn, conn_fmul, conn_fmul, map_mul, pullAlg_gaugeElt, pullAlg_conn]

theorem mpullback_gaugeForm (γ γi : EndMap I M V) (η : SmoothForm I M (V →L[ℂ] V) 1) :
    SmoothForm.mpullback f hf (gaugeForm γ γi η) =
      gaugeForm (EndMap.comp f hf γ) (EndMap.comp f hf γi) (SmoothForm.mpullback f hf η) := by
  apply conn_injective
  rw [← pullAlg_conn, conn_gaugeForm, conn_gaugeForm, gaugeConn, gaugeConn,
    GradedDifferential.gauge, GradedDifferential.gauge, map_add, map_mul, map_mul, map_mul,
    pullAlg_dAlg, pullAlg_gaugeElt, pullAlg_gaugeElt, pullAlg_conn]

theorem mpullback_mpullback {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*}
    [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' ∞ M''] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (g : M'' → M')
    (hg : ContMDiff I'' I' ∞ g) (φ : SmoothForm I M F k) :
    SmoothForm.mpullback g hg (SmoothForm.mpullback f hf φ) =
      SmoothForm.mpullback (f ∘ g) (hf.comp hg) φ := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact (TauCeti.mpullback_comp (F := F) (hg.mdifferentiable (by simp))
    (hf.mdifferentiable (by simp)) (φ : RoughForm I M F k)).symm

theorem mpullback_congr_fun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f g : M' → M} (h : f = g) (hf : ContMDiff I' I ∞ f) (hg : ContMDiff I' I ∞ g)
    (φ : SmoothForm I M F k) : SmoothForm.mpullback f hf φ = SmoothForm.mpullback g hg φ := by
  subst h
  rfl

end Pull

theorem mpullback_id' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ : SmoothForm I M F k) : SmoothForm.mpullback (id : M → M) contMDiff_id φ = φ := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback]
  exact TauCeti.mpullback_id (F := F) (φ : RoughForm I M F k)

/-! ### Straight paths of connections on the cylinder -/

section Cylinder
variable (I M V)

/-- The model of the cylinder `M × [0,1]`. -/
abbrev cylModel := I.prod (𝓡∂ 1)

theorem cyl_fst_smooth : ContMDiff (cylModel I) I ∞ (Prod.fst : M × Icc (0 : ℝ) 1 → M) :=
  contMDiff_fst

theorem cyl_time_smooth :
    ContMDiff (cylModel I) 𝓘(ℝ) ∞ (fun p : M × Icc (0 : ℝ) 1 => (p.2 : ℝ)) :=
  contMDiff_subtypeVal_Icc.comp contMDiff_snd

/-- The function `t · 1` on the cylinder. -/
def timeMap : EndMap (cylModel I) (M × Icc (0 : ℝ) 1) V :=
  ⟨fun p => (p.2 : ℝ) • (1 : V →L[ℂ] V),
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : V →L[ℂ] V)).contMDiff.comp
      (cyl_time_smooth I M)⟩

/-- The function `(1 - t) · 1` on the cylinder. -/
def coTimeMap : EndMap (cylModel I) (M × Icc (0 : ℝ) 1) V :=
  ⟨fun p => (1 - (p.2 : ℝ)) • (1 : V →L[ℂ] V),
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : V →L[ℂ] V)).contMDiff.comp
      (contMDiff_const.sub (cyl_time_smooth I M))⟩

variable {I M V}

/-- The straight path `(1 - t) η₀ + t η₁` of connections, as a connection on the cylinder. -/
def pathForm (η₀ η₁ : SmoothForm I M (V →L[ℂ] V) 1) :
    SmoothForm (cylModel I) (M × Icc (0 : ℝ) 1) (V →L[ℂ] V) 1 :=
  fmul (coTimeMap I M V) (SmoothForm.mpullback Prod.fst (cyl_fst_smooth I M) η₀) +
    fmul (timeMap I M V) (SmoothForm.mpullback Prod.fst (cyl_fst_smooth I M) η₁)

theorem mpullback_slice_fst (c : Icc (0 : ℝ) 1) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (φ : SmoothForm I M F k) :
    SmoothForm.mpullback (fun x : M => (x, c)) (slice_smooth c)
      (SmoothForm.mpullback Prod.fst (cyl_fst_smooth I M) φ) = φ := by
  rw [mpullback_mpullback]
  exact mpullback_id' φ

theorem mpullback_slice_one_pathForm (η₀ η₁ : SmoothForm I M (V →L[ℂ] V) 1) :
    SmoothForm.mpullback (fun x : M => (x, (1 : Icc (0 : ℝ) 1))) (slice_smooth 1)
      (pathForm η₀ η₁) = η₁ := by
  apply conn_injective
  rw [pathForm, map_add, mpullback_fmul, mpullback_fmul, conn_add, conn_fmul, conn_fmul,
    mpullback_slice_fst, mpullback_slice_fst,
    gaugeElt_of_zero _ (fun x => by
      change (1 - ((1 : Icc (0 : ℝ) 1) : ℝ)) • (1 : V →L[ℂ] V) = 0
      rw [Icc.coe_one, sub_self, zero_smul]),
    gaugeElt_of_one _ (fun x => by
      change (((1 : Icc (0 : ℝ) 1) : ℝ)) • (1 : V →L[ℂ] V) = 1
      rw [Icc.coe_one, one_smul]), zero_mul, zero_add, one_mul]

theorem mpullback_slice_zero_pathForm (η₀ η₁ : SmoothForm I M (V →L[ℂ] V) 1) :
    SmoothForm.mpullback (fun x : M => (x, (0 : Icc (0 : ℝ) 1))) (slice_smooth 0)
      (pathForm η₀ η₁) = η₀ := by
  apply conn_injective
  rw [pathForm, map_add, mpullback_fmul, mpullback_fmul, conn_add, conn_fmul, conn_fmul,
    mpullback_slice_fst, mpullback_slice_fst,
    gaugeElt_of_one _ (fun x => by
      change (1 - ((0 : Icc (0 : ℝ) 1) : ℝ)) • (1 : V →L[ℂ] V) = 1
      rw [Icc.coe_zero, sub_zero, one_smul]),
    gaugeElt_of_zero _ (fun x => by
      change (((0 : Icc (0 : ℝ) 1) : ℝ)) • (1 : V →L[ℂ] V) = 0
      rw [Icc.coe_zero, zero_smul]), zero_mul, add_zero, one_mul]

section Product
variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
variable (g : M' → M) (hg : ContMDiff I' I ∞ g)

theorem prodMap_smooth' {g' : M' → M} (hg' : ContMDiff I' I ∞ g') :
    ContMDiff (cylModel I') (cylModel I) ∞ (Prod.map g' (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)) :=
  (hg'.comp contMDiff_fst).prodMk contMDiff_snd

/-- Straight paths are natural under `g × id`. -/
theorem mpullback_prodMap_pathForm (η₀ η₁ : SmoothForm I M (V →L[ℂ] V) 1) :
    SmoothForm.mpullback (Prod.map g id) (prodMap_smooth' hg) (pathForm η₀ η₁) =
      pathForm (SmoothForm.mpullback g hg η₀) (SmoothForm.mpullback g hg η₁) := by
  have hfst (φ : SmoothForm I M (V →L[ℂ] V) 1) :
      SmoothForm.mpullback (Prod.map g id) (prodMap_smooth' hg)
        (SmoothForm.mpullback Prod.fst (cyl_fst_smooth I M) φ) =
      SmoothForm.mpullback Prod.fst (cyl_fst_smooth I' M') (SmoothForm.mpullback g hg φ) := by
    rw [mpullback_mpullback, mpullback_mpullback]
    rfl
  rw [pathForm, pathForm, map_add, mpullback_fmul, mpullback_fmul, hfst, hfst]
  rfl

/-- The transgression is natural under `g × id`. -/
theorem mpullback_transgression
    (Q : SmoothForm (cylModel I) (M × Icc (0 : ℝ) 1) (V →L[ℂ] V) 1) (k n : ℕ) :
    SmoothForm.mpullback g hg (transgression Q k n) =
      transgression (SmoothForm.mpullback (Prod.map g id) (prodMap_smooth' hg) Q) k n := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, coe_transgression, coe_transgression, chernTotal_mpullback,
    pullScalar_apply, SmoothForm.coe_mpullback]
  exact (homotopyOperator_mpullback_prodMap_id_of_isSmoothForm (hg.mdifferentiable (by simp))
    (((chernTotal Q k) (n + 1)).isSmoothForm.of_le (by simp))).symm

end Product

/-- **Gauge independence of the transgression.** -/
theorem transgression_gauge_exact (γ γi : EndMap I M V) (h₁ : ∀ x, γi x * γ x = 1)
    (h₂ : ∀ x, γ x * γi x = 1) (η : SmoothForm I M (V →L[ℂ] V) 1) (k n : ℕ) :
    ∃ β : SmoothForm I M ℂ n,
      transgression (pathForm η (gaugeForm γ γi η)) k (n + 1) -
        transgression (pathForm 0 (gaugeForm γ γi 0)) k (n + 1) = mextDerivₗ I n β := by
  -- the path `s ↦ sη` and its gauge transform, on the cylinder `N = M × [0,1]`
  let p := cyl_fst_smooth I M
  let γN := EndMap.comp (Prod.fst : M × Icc (0 : ℝ) 1 → M) p γ
  let γNi := EndMap.comp (Prod.fst : M × Icc (0 : ℝ) 1 → M) p γi
  let ηN := pathForm (0 : SmoothForm I M (V →L[ℂ] V) 1) η
  let ηN' := gaugeForm γN γNi ηN
  -- the transgression between them is closed
  let Θ := transgression (pathForm ηN ηN') k (n + 1)
  have hΘ : mextDerivₗ (cylModel I) (n + 1) Θ = 0 := by
    rw [mextDeriv_transgression, mpullback_slice_one_pathForm, mpullback_slice_zero_pathForm,
      chernTotal_gaugeForm γN γNi (fun x => h₁ x.1) (fun x => h₂ x.1), sub_self]
  have hMfd : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (by first | simp | exact le_of_eq rfl)
  let β : SmoothForm I M ℂ n :=
    ⟨homotopyOperator Θ.1, (IsSmoothForm.homotopyOperator (r := ⊤) Θ.isSmoothForm).mem_smoothBundleForms⟩
  have hslice (c : Icc (0 : ℝ) 1) (e : SmoothForm I M (V →L[ℂ] V) 1)
      (he : SmoothForm.mpullback (fun x : M => (x, c)) (slice_smooth c) ηN = e) :
      SmoothForm.mpullback (fun x : M => (x, c)) (slice_smooth c) Θ =
        transgression (pathForm e (gaugeForm γ γi e)) k (n + 1) := by
    rw [mpullback_transgression (fun x : M => (x, c)) (slice_smooth c),
      mpullback_prodMap_pathForm (fun x : M => (x, c)) (slice_smooth c), mpullback_gaugeForm, he]
    rfl
  refine ⟨β, ?_⟩
  rw [← hslice 1 η (mpullback_slice_one_pathForm 0 η),
    ← hslice 0 0 (mpullback_slice_zero_pathForm 0 η)]
  apply Subtype.ext
  funext x
  have hc : mextDeriv Θ.1 = 0 :=
    (SmoothForm.isClosed_def _).mp ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr hΘ)
  have key := mextDeriv_homotopyOperator (Θ.isSmoothForm.of_le (by simp)) hc x
  rw [mextDerivₗ_apply]
  simpa only [SmoothForm.coe_mpullback, Submodule.coe_sub, Pi.sub_apply] using key.symm

end Cylinder

end CartanDetection
