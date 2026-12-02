module
public import CartanDetection.Lib.TransgressionGauge
public import CartanDetection.Lib.BetaConstant

/-! Identification of the transgression along the straight path from `0` to `γ⁻¹dγ` with the
odd Chern forms. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum Set
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### Degree-zero elements -/

/-- A function with central values gives a central element of the total ring. -/
theorem gaugeElt_central (f : EndMap I M V) (hf : ∀ x (A : V →L[ℂ] V), f x * A = A * f x)
    (a : FormAlg I M V) : gaugeElt f * a = a * gaugeElt f := by
  induction a using DirectSum.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | of k φ =>
    have key (φ : SmoothForm I M (V →L[ℂ] V) k) :
        hom 0 (SmoothForm.ofFunction f) * hom k φ = hom k φ * hom 0 (SmoothForm.ofFunction f) := by
      rw [hom_mul_hom, hom_mul_hom]
      refine hom_eq_of_sim (Sim.of_apply (Nat.zero_add k) fun x v => ?_)
      rw [SmoothForm.wedgeWith_apply_zero_right, SmoothForm.wedgeWith_flip,
        SmoothForm.wedgeWith_apply_zero_right]
      simp only [Nat.zero_mul, pow_zero, one_smul, ContinuousLinearMap.flip_apply, mulR_apply]
      rw [ofFunction_apply']
      exact (hf x (φ.1 x v)).symm
    exact key φ

theorem gaugeElt_mul_gaugeElt (f g : EndMap I M V) :
    gaugeElt f * gaugeElt g = gaugeElt (EndMap.mul f g) := by
  change hom 0 (SmoothForm.ofFunction f) * hom 0 (SmoothForm.ofFunction g) = hom 0 _
  rw [hom_mul_hom]
  refine hom_eq_of_sim (Sim.of_apply (rfl : 0 + 0 = 0) fun x v => ?_)
  rw [ofFunction_apply', SmoothForm.wedgeWith_apply_zero_right, ofFunction_apply',
    ofFunction_apply', mulR_apply]
  rfl

theorem gaugeElt_sub (f g d : EndMap I M V) (hd : ∀ x, d x = f x - g x) :
    gaugeElt d = gaugeElt f - gaugeElt g := by
  have : SmoothForm.ofFunction d = SmoothForm.ofFunction f - SmoothForm.ofFunction g := by
    apply Subtype.ext
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    change (SmoothForm.ofFunction d).1 x v =
      (SmoothForm.ofFunction f).1 x v - (SmoothForm.ofFunction g).1 x v
    rw [ofFunction_apply', ofFunction_apply', ofFunction_apply', hd]
  change hom 0 (SmoothForm.ofFunction d) = _
  rw [this]
  exact map_sub (DirectSum.of (EndForms I M V) 0) _ _

theorem gaugeElt_congr {f g : EndMap I M V} (h : ∀ x, f x = g x) : gaugeElt f = gaugeElt g := by
  rw [show f = g from DFunLike.ext _ _ h]

theorem d_ofFunction_apply (F : EndMap I M V) (p : M) (w : Fin (0 + 1) → TangentSpace I p) :
    (mextDerivₗ I 0 (SmoothForm.ofFunction F)).1 p w = mvfderiv I F p (w 0) := by
  have h := mextDerivₗ_zero_apply (SmoothForm.ofFunction F) p (w 0)
  rw [SmoothForm.ofFunction_apply_zero] at h
  have hw : w = ![w 0] := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  exact (congrArg _ hw).trans h

/-! ### Functions of the time coordinate -/

section Scalar
variable (I M V)

/-- The function `g(t) · 1` on the cylinder. -/
def scalMap (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : EndMap (cylModel I) (M × Icc (0 : ℝ) 1) V :=
  ⟨fun p => g (p.2 : ℝ) • (1 : V →L[ℂ] V),
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : V →L[ℂ] V)).contMDiff.comp
      (hg.contMDiff.comp (cyl_time_smooth I M))⟩

variable {I M V}

theorem scalMap_apply (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (p : M × Icc (0 : ℝ) 1) :
    scalMap I M V g hg p = g (p.2 : ℝ) • (1 : V →L[ℂ] V) := rfl

theorem mvfderiv_scalMap (g g' : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hd : ∀ s, HasDerivAt g (g' s) s)
    (p : M × Icc (0 : ℝ) 1) (v : TangentSpace (cylModel I) p) :
    mvfderiv (cylModel I) (scalMap I M V g hg) p v =
      (mvfderiv (cylModel I) (fun q : M × Icc (0 : ℝ) 1 => (q.2 : ℝ)) p v * g' (p.2 : ℝ)) •
        (1 : V →L[ℂ] V) := by
  have hφ := (hd (p.2 : ℝ)).smul_const (1 : V →L[ℂ] V)
  have h := mvfderiv_comp_apply_of_differentiableAt (I := cylModel I)
    (g := fun q : M × Icc (0 : ℝ) 1 => (q.2 : ℝ)) (φ := fun s : ℝ => g s • (1 : V →L[ℂ] V))
    (x := p) hφ.differentiableAt ((cyl_time_smooth I M).mdifferentiable (by simp) p) v
  refine h.trans ?_
  rw [hφ.hasFDerivAt.fderiv]
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_smul]

/-- The chain rule `d(g(t)·1) = dt · g'(t)` in the total ring. -/
theorem dAlg_scalMap (g g' : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
    (hd : ∀ s, HasDerivAt g (g' s) s) :
    dAlg (gaugeElt (scalMap I M V g hg)) =
      dAlg (gaugeElt (scalMap I M V id contDiff_id)) * gaugeElt (scalMap I M V g' hg') := by
  change dAlg (hom 0 (SmoothForm.ofFunction (scalMap I M V g hg))) =
    dAlg (hom 0 (SmoothForm.ofFunction (scalMap I M V id contDiff_id))) *
      hom 0 (SmoothForm.ofFunction (scalMap I M V g' hg'))
  rw [dAlg_hom, dAlg_hom, hom_mul_hom]
  refine hom_eq_of_sim (Sim.of_apply (rfl : 0 + 1 = 0 + 1 + 0) fun p v => ?_)
  rw [SmoothForm.wedgeWith_apply_zero_right, ofFunction_apply', d_ofFunction_apply,
    d_ofFunction_apply, mulR_apply, mvfderiv_scalMap g g' hg hd,
    mvfderiv_scalMap id (fun _ => 1) contDiff_id (fun s => hasDerivAt_id s), scalMap_apply,
    smul_mul_smul_comm, mul_one, mul_one]
  rfl

end Scalar

section ScalarAlgebra

theorem scal_central (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (a : FormAlg (cylModel I) (M × Icc (0 : ℝ) 1) V) :
    gaugeElt (scalMap I M V g hg) * a = a * gaugeElt (scalMap I M V g hg) :=
  gaugeElt_central _ (fun p A => by
    rw [scalMap_apply, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]) a

theorem timeMap_eq :
    gaugeElt (timeMap I M V) = gaugeElt (scalMap I M V id contDiff_id) :=
  gaugeElt_congr fun _ => rfl

theorem scal_mul (g g' : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') :
    gaugeElt (scalMap I M V g hg) * gaugeElt (scalMap I M V g' hg') =
      gaugeElt (scalMap I M V (fun s => g s * g' s) (hg.mul hg')) := by
  rw [gaugeElt_mul_gaugeElt]
  exact gaugeElt_congr fun p => by
    change (g _ • (1 : V →L[ℂ] V)) * (g' _ • (1 : V →L[ℂ] V)) = _
    rw [smul_mul_smul_comm, mul_one]
    rfl

theorem scal_sub (g g' : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') :
    gaugeElt (scalMap I M V (fun s => g s - g' s) (hg.sub hg')) =
      gaugeElt (scalMap I M V g hg) - gaugeElt (scalMap I M V g' hg') :=
  gaugeElt_sub _ _ _ fun _ => sub_smul _ _ _

theorem scal_pow (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (k : ℕ) :
    gaugeElt (scalMap I M V q hq) ^ k =
      gaugeElt (scalMap I M V (fun s => q s ^ k) (hq.pow k)) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact (gaugeElt_of_one _ fun p => by
      change (q _ ^ 0) • (1 : V →L[ℂ] V) = 1
      rw [pow_zero, one_smul]).symm
  | succ k ih =>
    rw [pow_succ, ih, scal_mul]
    exact gaugeElt_congr fun p => by
      change (q _ ^ k * q _) • (1 : V →L[ℂ] V) = (q _ ^ (k + 1)) • (1 : V →L[ℂ] V)
      rw [pow_succ]

/-- The integrand `(s² - s)^k`. -/
def pathPoly (k : ℕ) (s : ℝ) : ℝ := (s * s - s) ^ k

theorem pathPoly_contDiff (k : ℕ) : ContDiff ℝ ∞ (pathPoly k) :=
  ((contDiff_id.mul contDiff_id).sub contDiff_id).pow k

/-- Its primitive vanishing at `0`. -/
def pathPrim (k : ℕ) (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, pathPoly k r

theorem pathPrim_hasDerivAt (k : ℕ) (s : ℝ) : HasDerivAt (pathPrim k) (pathPoly k s) s :=
  ((pathPoly_contDiff k).continuous.integral_hasStrictDerivAt 0 s).hasDerivAt

theorem pathPrim_contDiff (k : ℕ) : ContDiff ℝ ∞ (pathPrim k) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun s => (pathPrim_hasDerivAt k s).differentiableAt, ?_⟩
  rw [show deriv (pathPrim k) = pathPoly k from funext fun s => (pathPrim_hasDerivAt k s).deriv]
  exact pathPoly_contDiff k

theorem pathPrim_zero (k : ℕ) : pathPrim k 0 = 0 := intervalIntegral.integral_same

theorem time_sq_sub_pow (k : ℕ) :
    (gaugeElt (scalMap I M V id contDiff_id) * gaugeElt (scalMap I M V id contDiff_id) -
        gaugeElt (scalMap I M V id contDiff_id)) ^ k =
      gaugeElt (scalMap I M V (pathPoly k) (pathPoly_contDiff k)) := by
  rw [scal_mul, ← scal_sub, scal_pow]
  rfl

end ScalarAlgebra

/-! ### The flat connection `γ⁻¹dγ` -/

section Flat

theorem dAlg_conn_logDerivative (γ γi : EndMap I M V) (h₁ : ∀ x, γi x * γ x = 1)
    (h₂ : ∀ x, γ x * γi x = 1) :
    dAlg (conn (logDerivative γ γi)) =
      -(conn (logDerivative γ γi) * conn (logDerivative γ γi)) := by
  change dAlg (hom 1 (logDerivative γ γi)) =
    -(hom 1 (logDerivative γ γi) * hom 1 (logDerivative γ γi))
  rw [dAlg_hom, hom_mul_hom, ← hom_neg]
  exact hom_eq_of_sim (sim_mextDeriv_logDerivative γ γi h₁ h₂)

theorem conn_pow (θ : SmoothForm I M (V →L[ℂ] V) 1) (m : ℕ) :
    conn θ ^ m = hom m (endPow θ m) := by
  induction m with
  | zero => rw [pow_zero, endPow_zero]; rfl
  | succ m ih =>
    rw [pow_succ, ih, endPow_succ]
    exact hom_mul_hom _ _

/-- A constant scalar function times a homogeneous element. -/
theorem gaugeElt_const_mul (f : EndMap I M V) (c : ℝ) (hf : ∀ x, f x = c • 1) {m : ℕ}
    (α : SmoothForm I M (V →L[ℂ] V) m) : gaugeElt f * hom m α = hom m (c • α) := by
  change hom 0 (SmoothForm.ofFunction f) * hom m α = _
  rw [hom_mul_hom]
  refine hom_eq_of_sim (Sim.of_apply (Nat.zero_add m) fun x v => ?_)
  change c • α.1 x v = _
  rw [SmoothForm.wedgeWith_flip, SmoothForm.wedgeWith_apply_zero_right]
  simp only [Nat.zero_mul, pow_zero, one_smul, ContinuousLinearMap.flip_apply, mulR_apply]
  rw [ofFunction_apply', hf, smul_mul_assoc, one_mul]
  rfl

end Flat

/-! ### Forms without a time component are killed by the homotopy operator -/

section NoTime

theorem homotopyOperator_scal_pull (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) {m : ℕ}
    (α : SmoothForm I M (V →L[ℂ] V) (m + 1)) :
    homotopyOperator ((trAlg (gaugeElt (scalMap I M V g hg) *
      pullAlg Prod.fst (cyl_fst_smooth I M) (hom (m + 1) α))) (m + 1)).1 = 0 := by
  let X := SmoothForm.wedgeWith (mulR (V := V)) (SmoothForm.ofFunction (scalMap I M V g hg))
    (SmoothForm.mpullback Prod.fst (cyl_fst_smooth I M) α)
  let X' := LinearEquiv.cast (R := ℝ)
    (M := fun q : ℕ ↦ SmoothForm (cylModel I) (M × Icc (0 : ℝ) 1) (V →L[ℂ] V) q)
    (Nat.zero_add (m + 1)) X
  have e : gaugeElt (scalMap I M V g hg) * pullAlg Prod.fst (cyl_fst_smooth I M)
      (hom (m + 1) α) = hom (m + 1) X' := by
    change hom 0 (SmoothForm.ofFunction (scalMap I M V g hg)) * _ = _
    rw [pullAlg_hom, hom_mul_hom, hom_cast]
  rw [e, trAlg_hom, DirectSum.of_eq_same]
  funext x
  refine homotopyOperator_apply_eq_zero fun t v => ?_
  rw [mapCoeff_apply', SmoothForm.cast_apply, SmoothForm.wedgeWith_flip,
    SmoothForm.wedgeWith_apply_zero_right, SmoothForm.coe_mpullback, mpullback_apply]
  have hz : (α.1 x) (fun i => mfderiv (cylModel I) I Prod.fst (x, t)
      (((Matrix.vecCons ((0 : E), (1 : TangentSpace (𝓡∂ 1) t)) v ∘
        Fin.cast (Nat.zero_add (m + 1))) ∘ Fin.cast (Nat.add_comm (m + 1) 0)) i)) = 0 := by
    refine (α.1 x).map_coord_zero 0 ?_
    rw [mfderiv_fst]
    rfl
  simp only [Nat.zero_mul, pow_zero, one_smul, ContinuousLinearMap.flip_apply, mulR_apply]
  refine (congrArg (fun z => trC ((SmoothForm.ofFunction (scalMap I M V g hg)).1 (x, t) 0 * z))
    hz).trans ?_
  simp only [mul_zero, map_zero]

end NoTime

/-! ### The transgression along the straight path to `γ⁻¹dγ` -/

section Identify
variable (γ γi : EndMap I M V) (h₁ : ∀ x, γi x * γ x = 1) (h₂ : ∀ x, γ x * γi x = 1)
include h₁ h₂

theorem chernTotal_pathForm_logDerivative (k : ℕ) :
    chernTotal (pathForm 0 (logDerivative γ γi)) (k + 1) =
      (k + 1) • dScalar (trAlg (gaugeElt (scalMap I M V (pathPrim k) (pathPrim_contDiff k)) *
        pullAlg Prod.fst (cyl_fst_smooth I M) (conn (logDerivative γ γi)) ^ (2 * k + 1))) := by
  let θ := logDerivative γ γi
  let t : FormAlg (cylModel I) (M × Icc (0 : ℝ) 1) V := gaugeElt (scalMap I M V id contDiff_id)
  let Θ := pullAlg Prod.fst (cyl_fst_smooth I M) (conn θ)
  have hconn : conn (pathForm 0 θ) = t * Θ := by
    rw [pathForm, conn_add, conn_fmul, conn_fmul, map_zero, conn_zero, mul_zero, zero_add,
      timeMap_eq]
    exact congrArg (t * ·) (pullAlg_conn Prod.fst (cyl_fst_smooth I M) θ).symm
  have hΘ : epsAlg Θ = -Θ := by
    rw [show Θ = conn _ from pullAlg_conn _ _ _]
    exact eps_conn _
  have hDΘ : dAlg Θ = -(Θ * Θ) := by
    change dAlg (pullAlg _ _ (conn θ)) = _
    rw [← pullAlg_dAlg, dAlg_conn_logDerivative γ γi h₁ h₂, map_neg, map_mul]
  have hDG : dAlg (gaugeElt (scalMap I M V (pathPrim k) (pathPrim_contDiff k))) =
      dAlg t * (t * t - t) ^ k := by
    rw [time_sq_sub_pow]
    exact dAlg_scalMap _ _ _ _ (pathPrim_hasDerivAt k)
  rw [chernTotal, curvAlg, hconn, ← trAlg_dAlg]
  exact GradedDifferential.trace_path_pow_exact isGradedDerivation
    (scal_central id contDiff_id) (eps_gaugeElt _) hΘ hDΘ formAlg_two_torsion_free trAlg
    (fun a b ha hb => tr_anticomm a b ha hb) scalarForms_two_torsion_free k (eps_gaugeElt _)
    (scal_central _ _) hDG

end Identify

theorem scalar_nsmul_apply {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] (n : ℕ) (s : ScalarForms J N) (i : ℕ) :
    (n • s) i = (n : ℝ) • s i := by
  induction n with
  | zero => rw [zero_nsmul, Nat.cast_zero, zero_smul, DirectSum.zero_apply]
  | succ n ih => rw [succ_nsmul, DirectSum.add_apply, ih, Nat.cast_succ, add_smul, one_smul]

/-- The slice of a scalar multiple of a pulled-back form. -/
theorem slice_trace_scal (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (c : Icc (0 : ℝ) 1) {m : ℕ}
    (α : SmoothForm I M (V →L[ℂ] V) m) :
    SmoothForm.mpullback (fun x : M => (x, c)) (slice_smooth c)
      ((trAlg (gaugeElt (scalMap I M V g hg) *
        pullAlg Prod.fst (cyl_fst_smooth I M) (hom m α))) m) =
      g (c : ℝ) • SmoothForm.mapCoeff trC α := by
  rw [← pullScalar_apply, ← trAlg_pullAlg, map_mul, pullAlg_gaugeElt, pullAlg_hom, pullAlg_hom,
    mpullback_slice_fst, gaugeElt_const_mul _ (g (c : ℝ)) (fun _ => rfl), trAlg_hom,
    DirectSum.of_eq_same, LinearMap.map_smul]

/-- The transgression along the straight path from `0` to `γ⁻¹dγ` is a constant multiple of
`tr((γ⁻¹dγ)^(2k+1))`; the constant is `(k+1) ∫₀¹ (s² - s)^k ds`. -/
theorem transgression_logDerivative (γ γi : EndMap I M V) (h₁ : ∀ x, γi x * γ x = 1)
    (h₂ : ∀ x, γ x * γi x = 1) (k : ℕ) :
    transgression (pathForm 0 (logDerivative γ γi)) (k + 1) (2 * k + 1) =
      (((k + 1 : ℕ) : ℝ) * pathPrim k 1) •
        SmoothForm.mapCoeff trC (endPow (logDerivative γ γi) (2 * k + 1)) := by
  let θ := logDerivative γ γi
  let α := endPow θ (2 * k + 1)
  let Gel : FormAlg (cylModel I) (M × Icc (0 : ℝ) 1) V :=
    gaugeElt (scalMap I M V (pathPrim k) (pathPrim_contDiff k))
  let W := Gel * pullAlg Prod.fst (cyl_fst_smooth I M) (hom (2 * k + 1) α)
  let ψ := (trAlg W) (2 * k + 1)
  have hW : chernTotal (pathForm 0 θ) (k + 1) = (k + 1) • dScalar (trAlg W) := by
    rw [chernTotal_pathForm_logDerivative γ γi h₁ h₂ k, ← map_pow, conn_pow]
  have hcomp : (chernTotal (pathForm 0 θ) (k + 1)) (2 * k + 1 + 1) =
      ((k + 1 : ℕ) : ℝ) • mextDerivₗ (cylModel I) (2 * k + 1) ψ := by
    rw [hW, scalar_nsmul_apply, dScalar_apply]
  have hψ0 : homotopyOperator ψ.1 = 0 := homotopyOperator_scal_pull _ _ α
  have hs1 : SmoothForm.mpullback (fun x : M => (x, (1 : Icc (0 : ℝ) 1))) (slice_smooth 1) ψ =
      pathPrim k 1 • SmoothForm.mapCoeff trC α := by
    have := slice_trace_scal (pathPrim k) (pathPrim_contDiff k) (1 : Icc (0 : ℝ) 1) α
    rwa [Icc.coe_one] at this
  have hs0 : SmoothForm.mpullback (fun x : M => (x, (0 : Icc (0 : ℝ) 1))) (slice_smooth 0) ψ =
      0 := by
    have := slice_trace_scal (pathPrim k) (pathPrim_contDiff k) (0 : Icc (0 : ℝ) 1) α
    rwa [Icc.coe_zero, pathPrim_zero, zero_smul] at this
  apply Subtype.ext
  rw [coe_transgression, hcomp]
  funext x
  have key := mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv
    (ψ.isSmoothForm.of_le (by simp)) x
  have hd0 : mextDeriv (homotopyOperator ψ.1) x = 0 := by
    rw [hψ0]
    exact congrFun ((mextDerivₗ_apply (I := I) (2 * k) (0 : SmoothForm I M ℂ (2 * k))).symm.trans
      (congrArg Subtype.val (map_zero (mextDerivₗ I (2 * k) (F := ℂ))))) x
  rw [hd0, zero_add, ← SmoothForm.coe_mpullback _ (slice_smooth 1),
    ← SmoothForm.coe_mpullback _ (slice_smooth 0), hs1, hs0] at key
  change homotopyOperator (((k + 1 : ℕ) : ℝ) • (mextDerivₗ (cylModel I) (2 * k + 1) ψ).1) x = _
  rw [homotopyOperator_smul, mextDerivₗ_apply]
  change ((k + 1 : ℕ) : ℝ) • homotopyOperator (mextDeriv ψ.1) x = _
  rw [key, mul_smul, show (0 : SmoothForm I M ℂ (2 * k + 1)).1 x = 0 from rfl, sub_zero]
  rfl

/-- `z ↦ Re (c z)`. -/
def reMul (c : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM ∘L ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)

theorem reMul_trC (c : ℂ) (a : V →L[ℂ] V) : reMul c (trC a) = reTrace c a := rfl

/-- The odd Chern form in terms of the complex trace form `tr((γ⁻¹dγ)^(2k+1))`. Together with
`transgression_logDerivative` this expresses the transgression along the straight path from `0`
to `γ⁻¹dγ` as a constant multiple of the form whose real part defines the odd Chern form. -/
theorem oddChernForm_eq_reMul (γ γi : EndMap I M V) (k : ℕ) :
    oddChernForm γ γi k = SmoothForm.mapCoeff (reMul (oddCoefficient k))
      (SmoothForm.mapCoeff trC (endPow (logDerivative γ γi) (2 * k + 1))) := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [oddChernForm, mapCoeff_apply', mapCoeff_apply', mapCoeff_apply', reMul_trC]

/-! ### The constant and the comparison of normalizations -/

open scoped Nat in
theorem pathPrim_one (k : ℕ) :
    pathPrim k 1 = (-1 : ℝ) ^ k * ((k ! : ℝ) ^ 2 / ((2 * k + 1)! : ℕ)) := by
  rw [pathPrim, ← integral_pow_mul_one_sub_pow k, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  change (s * s - s) ^ k = (-1 : ℝ) ^ k * (s ^ k * (1 - s) ^ k)
  rw [← mul_pow, ← mul_pow]
  congr 1
  ring

open scoped Nat in
theorem coefficient_identity (k : ℕ) :
    evenCoefficient (k + 1) * (((((k + 1 : ℕ) : ℝ) * pathPrim k 1 : ℝ)) : ℂ) =
      -oddCoefficient k := by
  rw [pathPrim_one, evenCoefficient, oddCoefficient]
  have h1 : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (((2 * k + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [Nat.factorial_succ]
  push_cast
  have h3 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  have h4 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

theorem reMul_smul (c : ℂ) (r : ℝ) (z : ℂ) : reMul c (r • z) = reMul (c * (r : ℂ)) z := by
  change (c * (r • z)).re = (c * (r : ℂ) * z).re
  rw [Complex.real_smul, mul_assoc]

theorem reMul_neg (c z : ℂ) : reMul (-c) z = -reMul c z := by
  change (-c * z).re = -(c * z).re
  rw [neg_mul, Complex.neg_re]

theorem mapCoeff_reMul_smul (c : ℂ) (r : ℝ) {n : ℕ} (φ : SmoothForm I M ℂ n) :
    SmoothForm.mapCoeff (reMul c) (r • φ) = SmoothForm.mapCoeff (reMul (c * (r : ℂ))) φ := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', mapCoeff_apply']
  exact reMul_smul c r _

theorem mapCoeff_reMul_neg (c : ℂ) {n : ℕ} (φ : SmoothForm I M ℂ n) :
    SmoothForm.mapCoeff (reMul (-c)) φ = -SmoothForm.mapCoeff (reMul c) φ := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply']
  change _ = -((SmoothForm.mapCoeff (reMul c) φ).1 x v)
  rw [mapCoeff_apply']
  exact reMul_neg c _

/-- With the real Chern–Weil normalization, the transgression along the straight path from `0`
to `γ⁻¹dγ` is minus the odd Chern form. -/
theorem reMul_transgression_logDerivative (γ γi : EndMap I M V) (h₁ : ∀ x, γi x * γ x = 1)
    (h₂ : ∀ x, γ x * γi x = 1) (k : ℕ) :
    SmoothForm.mapCoeff (reMul (evenCoefficient (k + 1)))
      (transgression (pathForm 0 (logDerivative γ γi)) (k + 1) (2 * k + 1)) =
      -oddChernForm γ γi k := by
  rw [transgression_logDerivative γ γi h₁ h₂ k, oddChernForm_eq_reMul, mapCoeff_reMul_smul,
    coefficient_identity, mapCoeff_reMul_neg]

theorem gaugeForm_zero (γ γi : EndMap I M V) : gaugeForm γ γi 0 = logDerivative γ γi := by
  apply conn_injective
  rw [conn_gaugeForm, gaugeConn, GradedDifferential.gauge, conn_zero, mul_zero, zero_mul,
    zero_add]
  change hom 0 (SmoothForm.ofFunction γi) * dAlg (hom 0 (SmoothForm.ofFunction γ)) =
    hom 1 (logDerivative γ γi)
  rw [logDerivative, hom_cast, dAlg_hom, hom_mul_hom]

/-- **The odd Chern form as a transgression for an arbitrary connection.** For every connection
`η`, the odd Chern form of `γ` plus the normalized transgression along the straight path from `η`
to its gauge transform is exact. -/
theorem oddChernForm_add_transgression_exact (γ γi : EndMap I M V) (h₁ : ∀ x, γi x * γ x = 1)
    (h₂ : ∀ x, γ x * γi x = 1) (η : SmoothForm I M (V →L[ℂ] V) 1) (k : ℕ) :
    ∃ β : SmoothForm I M ℝ (2 * k),
      oddChernForm γ γi k + SmoothForm.mapCoeff (reMul (evenCoefficient (k + 1)))
        (transgression (pathForm η (gaugeForm γ γi η)) (k + 1) (2 * k + 1)) =
        mextDerivₗ I (2 * k) β := by
  obtain ⟨β, hβ⟩ := transgression_gauge_exact γ γi h₁ h₂ η (k + 1) (2 * k)
  refine ⟨SmoothForm.mapCoeff (reMul (evenCoefficient (k + 1))) β, ?_⟩
  rw [SmoothForm.mextDerivₗ_mapCoeff, ← hβ, map_sub, gaugeForm_zero,
    reMul_transgression_logDerivative γ γi h₁ h₂ k]
  abel

end CartanDetection
