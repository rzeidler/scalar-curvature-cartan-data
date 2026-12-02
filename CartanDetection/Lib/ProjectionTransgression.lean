module
public import CartanDetection.Lib.TransgressionOdd

/-! The even–odd product formula for one projection. For a smooth projection-valued map `P` and
an invertible scalar function `z`, the gauge transformation `a = 1 + (z - 1)P` is parallel up to
the scalar `z` for the connection `[P, dP]`; hence its odd Chern form is, up to an exact form,
the trace of `z⁻¹dz · P · F^k`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum Set
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### The homotopy operator on elements without a time component -/

section General

theorem trAlg_scal_pull_hom_ne (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) {j n : ℕ} (hjn : j ≠ n)
    (α : SmoothForm I M (V →L[ℂ] V) j) :
    (trAlg (gaugeElt (scalMap I M V g hg) *
      pullAlg Prod.fst (cyl_fst_smooth I M) (hom j α))) n = 0 := by
  change (trAlg (hom 0 (SmoothForm.ofFunction (scalMap I M V g hg)) * _)) n = 0
  rw [pullAlg_hom, hom_mul_hom, trAlg_hom]
  exact DirectSum.of_eq_of_ne _ _ _ (fun e => hjn (by omega))

/-- The homotopy operator kills the trace of `g(t)` times any element pulled back from `M`. -/
theorem homotopyOperator_scal_pull_all (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (m : ℕ)
    (Y : FormAlg I M V) :
    homotopyOperator ((trAlg (gaugeElt (scalMap I M V g hg) *
      pullAlg Prod.fst (cyl_fst_smooth I M) Y)) (m + 1)).1 = 0 := by
  induction Y using DirectSum.induction_on with
  | zero =>
    rw [map_zero, mul_zero, map_zero, DirectSum.zero_apply]
    exact homotopyOperator_zero
  | add a b ha hb =>
    rw [map_add, mul_add, map_add, DirectSum.add_apply]
    refine (homotopyOperator_add (SmoothForm.isSmoothForm _ |>.of_le (by simp))
      (SmoothForm.isSmoothForm _ |>.of_le (by simp))).trans ?_
    rw [ha, hb, add_zero]
  | of j α =>
    by_cases h : j = m + 1
    · subst h
      exact homotopyOperator_scal_pull g hg α
    · have h0 := trAlg_scal_pull_hom_ne (I := I) (M := M) g hg h α
      change homotopyOperator ((trAlg (gaugeElt (scalMap I M V g hg) *
        pullAlg Prod.fst (cyl_fst_smooth I M) (hom j α))) (m + 1)).1 = 0
      rw [h0]
      exact homotopyOperator_zero

theorem slice_trace_scal_hom (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (c : Icc (0 : ℝ) 1) (j m : ℕ)
    (α : SmoothForm I M (V →L[ℂ] V) j) :
    SmoothForm.mpullback (fun x : M => (x, c)) (slice_smooth c)
      ((trAlg (gaugeElt (scalMap I M V g hg) *
        pullAlg Prod.fst (cyl_fst_smooth I M) (hom j α))) m) =
      g (c : ℝ) • (trAlg (hom j α)) m := by
  by_cases h : j = m
  · subst h
    refine (slice_trace_scal g hg c α).trans ?_
    rw [trAlg_hom, DirectSum.of_eq_same]
  · have h0 := trAlg_scal_pull_hom_ne (I := I) (M := M) g hg h α
    have h1 : (trAlg (hom j α)) m = 0 := by
      rw [trAlg_hom]
      exact DirectSum.of_eq_of_ne _ _ _ (fun e => h e.symm)
    rw [h0, h1, map_zero, smul_zero]

/-- The slice at time `c` of the trace of `g(t)` times an element pulled back from `M`. -/
theorem slice_trace_scal_all (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (c : Icc (0 : ℝ) 1) (m : ℕ)
    (Y : FormAlg I M V) :
    SmoothForm.mpullback (fun x : M => (x, c)) (slice_smooth c)
      ((trAlg (gaugeElt (scalMap I M V g hg) *
        pullAlg Prod.fst (cyl_fst_smooth I M) Y)) m) = g (c : ℝ) • (trAlg Y) m := by
  induction Y using DirectSum.induction_on with
  | zero => simp only [map_zero, mul_zero, DirectSum.zero_apply, smul_zero]
  | add a b ha hb =>
    rw [map_add, mul_add, map_add, DirectSum.add_apply, map_add, ha, hb, map_add,
      DirectSum.add_apply, smul_add]
  | of j α => exact slice_trace_scal_hom g hg c j m α

end General

/-! ### The homotopy operator on smooth complex forms -/

section HomotopyOperator

/-- The homotopy operator as a map of smooth complex-valued forms. -/
def hOp {n : ℕ} (φ : SmoothForm (cylModel I) (M × Icc (0 : ℝ) 1) ℂ (n + 1)) :
    SmoothForm I M ℂ n :=
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (by first | simp | exact le_of_eq rfl)
  ⟨homotopyOperator φ.1,
    (IsSmoothForm.homotopyOperator (r := ⊤) φ.isSmoothForm).mem_smoothBundleForms⟩

theorem coe_hOp {n : ℕ} (φ : SmoothForm (cylModel I) (M × Icc (0 : ℝ) 1) ℂ (n + 1)) :
    (hOp φ).1 = homotopyOperator φ.1 := rfl

theorem transgression_eq_hOp (η : SmoothForm (cylModel I) (M × Icc (0 : ℝ) 1) (V →L[ℂ] V) 1)
    (k n : ℕ) : transgression η k n = hOp ((chernTotal η k) (n + 1)) := rfl

theorem hOp_add {n : ℕ} (φ ψ : SmoothForm (cylModel I) (M × Icc (0 : ℝ) 1) ℂ (n + 1)) :
    hOp (φ + ψ) = hOp φ + hOp ψ :=
  Subtype.ext (homotopyOperator_add (φ.isSmoothForm.of_le (by simp))
    (ψ.isSmoothForm.of_le (by simp)))

theorem hOp_smul {n : ℕ} (r : ℝ) (φ : SmoothForm (cylModel I) (M × Icc (0 : ℝ) 1) ℂ (n + 1)) :
    hOp (r • φ) = r • hOp φ :=
  Subtype.ext (homotopyOperator_smul r φ.1)

theorem hOp_sub {n : ℕ} (φ ψ : SmoothForm (cylModel I) (M × Icc (0 : ℝ) 1) ℂ (n + 1)) :
    hOp (φ - ψ) = hOp φ - hOp ψ := by
  have e : φ - ψ = φ + (-1 : ℝ) • ψ := by module
  rw [e, hOp_add, hOp_smul]
  module

theorem hOp_eq_zero {n : ℕ} {φ : SmoothForm (cylModel I) (M × Icc (0 : ℝ) 1) ℂ (n + 1)}
    (h : homotopyOperator φ.1 = 0) : hOp φ = 0 := Subtype.ext h

/-- The cochain homotopy identity when the homotopy operator vanishes on the form itself. -/
theorem hOp_mextDeriv {n : ℕ} (ψ : SmoothForm (cylModel I) (M × Icc (0 : ℝ) 1) ℂ (n + 1))
    (h0 : homotopyOperator ψ.1 = 0) :
    hOp (mextDerivₗ (cylModel I) (n + 1) ψ) =
      SmoothForm.mpullback (fun x : M => (x, (1 : Icc (0 : ℝ) 1))) (slice_smooth 1) ψ -
        SmoothForm.mpullback (fun x : M => (x, (0 : Icc (0 : ℝ) 1))) (slice_smooth 0) ψ := by
  apply Subtype.ext
  funext x
  have key := mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv
    (ψ.isSmoothForm.of_le (by simp)) x
  have hd0 : mextDeriv (homotopyOperator ψ.1) x = 0 := by
    rw [h0]
    exact congrFun ((mextDerivₗ_apply (I := I) n (0 : SmoothForm I M ℂ n)).symm.trans
      (congrArg Subtype.val (map_zero (mextDerivₗ I n (F := ℂ))))) x
  rw [hd0, zero_add] at key
  rw [coe_hOp, mextDerivₗ_apply, key]
  simp only [SmoothForm.coe_mpullback, Submodule.coe_sub, Pi.sub_apply]

end HomotopyOperator

/-! ### Transgression for a parallel, square-zero perturbation -/

section Perturb

theorem coTime_eq :
    gaugeElt (coTimeMap I M V) = 1 - gaugeElt (scalMap I M V id contDiff_id) := by
  have h1 : (1 : FormAlg (cylModel I) (M × Icc (0 : ℝ) 1) V) =
      gaugeElt (scalMap I M V (fun _ => 1) contDiff_const) :=
    (gaugeElt_of_one _ fun p => one_smul _ _).symm
  rw [h1]
  exact gaugeElt_sub _ _ _ fun p => by
    change (1 - (p.2 : ℝ)) • (1 : V →L[ℂ] V) = (1 : ℝ) • 1 - (p.2 : ℝ) • 1
    rw [sub_smul]

theorem scalar_sub_apply {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] (s s' : ScalarForms J N) (i : ℕ) :
    (s - s') i = s i - s' i := DirectSum.sub_apply s s' i

/-- If the difference `β` of two connections is square-zero, parallel for the first connection
`η` and commutes with its curvature, then the transgression along the straight path is
`(k+1) · tr(β F^k)`. -/
theorem transgression_perturb (η βf : SmoothForm I M (V →L[ℂ] V) 1)
    (hββ : conn βf * conn βf = 0)
    (hpar : dAlg (conn βf) + conn η * conn βf + conn βf * conn η = 0)
    (hβF : conn βf * curvAlg η = curvAlg η * conn βf) (k : ℕ) :
    transgression (pathForm η (η + βf)) (k + 1) (2 * k + 1) =
      ((k + 1 : ℕ) : ℝ) • (trAlg (conn βf * curvAlg η ^ k)) (2 * k + 1) := by
  let p := pullAlg (V := V) Prod.fst (cyl_fst_smooth I M)
  let t : FormAlg (cylModel I) (M × Icc (0 : ℝ) 1) V := gaugeElt (scalMap I M V id contDiff_id)
  let Y := conn βf * curvAlg η ^ k
  have hconn : conn (pathForm η (η + βf)) = p (conn η) + t * p (conn βf) := by
    rw [pathForm, conn_add, conn_fmul, conn_fmul, map_add, conn_add, coTime_eq, timeMap_eq,
      ← pullAlg_conn, ← pullAlg_conn]
    change (1 - t) * p (conn η) + t * (p (conn η) + p (conn βf)) = _
    noncomm_ring
  have hcurv : GradedDifferential.curv dAlg (p (conn η)) = p (curvAlg η) := by
    rw [curvAlg, GradedDifferential.curv, GradedDifferential.curv, map_add, map_mul,
      pullAlg_dAlg]
  have hββ' : p (conn βf) * p (conn βf) = 0 := by rw [← map_mul, hββ, map_zero]
  have hpar' : dAlg (p (conn βf)) + p (conn η) * p (conn βf) + p (conn βf) * p (conn η) = 0 := by
    rw [← pullAlg_dAlg, ← map_mul, ← map_mul, ← map_add, ← map_add, hpar, map_zero]
  have hβF' : p (conn βf) * GradedDifferential.curv dAlg (p (conn η)) =
      GradedDifferential.curv dAlg (p (conn η)) * p (conn βf) := by
    rw [hcurv, ← map_mul, ← map_mul, hβF]
  have hεη : epsAlg (p (conn η)) = -p (conn η) := by
    rw [show p (conn η) = conn _ from pullAlg_conn _ _ _]; exact eps_conn _
  have hεβ : epsAlg (p (conn βf)) = -p (conn βf) := by
    rw [show p (conn βf) = conn _ from pullAlg_conn _ _ _]; exact eps_conn _
  have htr := GradedDifferential.trace_perturb_pow isGradedDerivation
    (scal_central (I := I) (M := M) (V := V) id contDiff_id) (eps_gaugeElt _) hεη hεβ hββ' hpar'
    hβF' trAlg k
  have hY : p (conn βf) * GradedDifferential.curv dAlg (p (conn η)) ^ k = p Y := by
    rw [hcurv, ← map_pow, ← map_mul]
  have hlei : dAlg t * p Y = dAlg (t * p Y) - t * p (dAlg Y) := by
    rw [isGradedDerivation.leibniz, eps_gaugeElt, pullAlg_dAlg]
    noncomm_ring
  have htotal : chernTotal (pathForm η (η + βf)) (k + 1) =
      pullScalar Prod.fst (cyl_fst_smooth I M) (trAlg (curvAlg η ^ (k + 1))) +
        (k + 1) • (dScalar (trAlg (t * p Y)) - trAlg (t * p (dAlg Y))) := by
    rw [chernTotal, curvAlg, hconn, htr, hY, hlei, map_sub, trAlg_dAlg, hcurv, ← map_pow,
      trAlg_pullAlg]
  rw [transgression_eq_hOp, htotal, DirectSum.add_apply, scalar_nsmul_apply, scalar_sub_apply,
    dScalar_apply, pullScalar_apply, hOp_add, hOp_smul, hOp_sub]
  have h1 : hOp (SmoothForm.mpullback Prod.fst (cyl_fst_smooth I M)
      ((trAlg (curvAlg η ^ (k + 1))) (2 * k + 1 + 1))) = 0 :=
    hOp_eq_zero (by rw [SmoothForm.coe_mpullback]; exact homotopyOperator_mpullback_fst _)
  have h3 : hOp ((trAlg (t * p (dAlg Y))) (2 * k + 1 + 1)) = 0 :=
    hOp_eq_zero (homotopyOperator_scal_pull_all id contDiff_id (2 * k + 1) (dAlg Y))
  have h2 : hOp (mextDerivₗ (cylModel I) (2 * k + 1) ((trAlg (t * p Y)) (2 * k + 1))) =
      (trAlg Y) (2 * k + 1) := by
    rw [hOp_mextDeriv _ (homotopyOperator_scal_pull_all id contDiff_id (2 * k) Y),
      slice_trace_scal_all id contDiff_id 1, slice_trace_scal_all id contDiff_id 0]
    simp only [id, Icc.coe_one, Icc.coe_zero, one_smul, zero_smul, sub_zero]
  rw [h1, h2, h3, zero_add, sub_zero]

end Perturb

/-! ### One projection -/

section Projection

/-- A complex scalar function as an endomorphism-valued function. -/
def scalarEnd (c : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : EndMap I M V :=
  ⟨fun x => c x • (1 : V →L[ℂ] V),
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (1 : V →L[ℂ] V)).restrictScalars
      ℝ).contMDiff.comp c.contMDiff⟩

/-- The gauge transformation `1 + (c - 1)P`. -/
def projGaugeMap (P : EndMap I M V) (c : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : EndMap I M V :=
  ⟨fun x => 1 + (scalarEnd c x - 1) * P x,
    contMDiff_const.add ((contDiff_mul (𝕜 := ℝ) (𝔸 := V →L[ℂ] V) (n := ∞)).contMDiff.comp
      (((scalarEnd (V := V) c).contMDiff.sub contMDiff_const).prodMk_space P.contMDiff))⟩

theorem hom_sub (k : ℕ) (φ ψ : SmoothForm I M (V →L[ℂ] V) k) :
    hom k (φ - ψ) = hom k φ - hom k ψ := map_sub (DirectSum.of (EndForms I M V) k) φ ψ

theorem gaugeElt_projGaugeMap (P : EndMap I M V) (c : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    gaugeElt (projGaugeMap P c) =
      GradedDifferential.projGauge (gaugeElt (scalarEnd c)) (gaugeElt P) := by
  rw [GradedDifferential.projGauge, sub_mul, one_mul, gaugeElt_mul_gaugeElt]
  change hom 0 (SmoothForm.ofFunction (projGaugeMap P c)) =
    1 + (hom 0 (SmoothForm.ofFunction (EndMap.mul (scalarEnd c) P)) -
      hom 0 (SmoothForm.ofFunction P))
  rw [← hom_one, ← hom_sub, ← hom_add]
  refine congrArg (hom 0) (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
  change _ = (oneForm (I := I) (M := M) (V := V)).1 x v +
    ((SmoothForm.ofFunction (EndMap.mul (scalarEnd c) P)).1 x v -
      (SmoothForm.ofFunction P).1 x v)
  rw [ofFunction_apply', ofFunction_apply', ofFunction_apply', oneForm_apply]
  change 1 + (scalarEnd c x - 1) * P x = 1 + (scalarEnd c x * P x - P x)
  rw [sub_mul, one_mul]

/-- The connection form `P dP - dP P`. -/
def projConnForm (P : EndMap I M V) : SmoothForm I M (V →L[ℂ] V) 1 :=
  (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M (V →L[ℂ] V) q)
    (show 0 + (0 + 1) = 1 by omega)
    (SmoothForm.wedgeWith (mulR (V := V)) (SmoothForm.ofFunction P)
      (mextDerivₗ I 0 (SmoothForm.ofFunction P))) : SmoothForm I M (V →L[ℂ] V) 1) -
  (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M (V →L[ℂ] V) q)
    (show 0 + 1 + 0 = 1 by omega)
    (SmoothForm.wedgeWith (mulR (V := V)) (mextDerivₗ I 0 (SmoothForm.ofFunction P))
      (SmoothForm.ofFunction P)) : SmoothForm I M (V →L[ℂ] V) 1)

theorem conn_projConnForm (P : EndMap I M V) :
    conn (projConnForm P) = GradedDifferential.projConn dAlg (gaugeElt P) := by
  change hom 1 (projConnForm P) = hom 0 (SmoothForm.ofFunction P) *
    dAlg (hom 0 (SmoothForm.ofFunction P)) -
      dAlg (hom 0 (SmoothForm.ofFunction P)) * hom 0 (SmoothForm.ofFunction P)
  rw [projConnForm, hom_sub, hom_cast, hom_cast, dAlg_hom, hom_mul_hom, hom_mul_hom]

/-- The form `c⁻¹ dc · P`. -/
def shiftForm (P : EndMap I M V) (c ci : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    SmoothForm I M (V →L[ℂ] V) 1 :=
  LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M (V →L[ℂ] V) q)
    (show 0 + (0 + 1) + 0 = 1 by omega)
    (SmoothForm.wedgeWith (mulR (V := V))
      (SmoothForm.wedgeWith (mulR (V := V)) (SmoothForm.ofFunction (scalarEnd (V := V) ci))
        (mextDerivₗ I 0 (SmoothForm.ofFunction (scalarEnd (V := V) c))))
      (SmoothForm.ofFunction P))

end Projection

section EvenOdd
variable (P : EndMap I M V) (hP : ∀ x, P x * P x = P x)
variable (c ci : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (hc₁ : ∀ x, ci x * c x = 1) (hc₂ : ∀ x, c x * ci x = 1)

theorem conn_shiftForm :
    conn (shiftForm P c ci) = GradedDifferential.projShift dAlg (gaugeElt (scalarEnd c))
      (gaugeElt (scalarEnd ci)) (gaugeElt P) := by
  change hom 1 (shiftForm P c ci) = hom 0 (SmoothForm.ofFunction (scalarEnd ci)) *
    dAlg (hom 0 (SmoothForm.ofFunction (scalarEnd c))) * hom 0 (SmoothForm.ofFunction P)
  rw [shiftForm, hom_cast, dAlg_hom, hom_mul_hom, hom_mul_hom]

theorem scalarEnd_central (d : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (a : FormAlg I M V) :
    gaugeElt (scalarEnd d) * a = a * gaugeElt (scalarEnd d) :=
  gaugeElt_central _ (fun x A => by
    change (d x • (1 : V →L[ℂ] V)) * A = A * (d x • (1 : V →L[ℂ] V))
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]) a

theorem scalarEnd_mul (d d' : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (h : ∀ x, d x * d' x = 1) :
    gaugeElt (scalarEnd (I := I) (M := M) (V := V) d) * gaugeElt (scalarEnd d') = 1 := by
  rw [gaugeElt_mul_gaugeElt]
  exact gaugeElt_of_one _ fun x => by
    change (d x • (1 : V →L[ℂ] V)) * (d' x • (1 : V →L[ℂ] V)) = 1
    rw [smul_mul_smul_comm, h, one_mul, one_smul]

include hP in
theorem gaugeElt_idem : gaugeElt P * gaugeElt P = gaugeElt P := by
  rw [gaugeElt_mul_gaugeElt]
  exact gaugeElt_congr hP

include hP hc₁ in
theorem projGaugeMap_inv (x : M) : projGaugeMap P ci x * projGaugeMap P c x = 1 := by
  change (1 + (ci x • (1 : V →L[ℂ] V) - 1) * P x) * (1 + (c x • (1 : V →L[ℂ] V) - 1) * P x) = 1
  have e (a : ℂ) : (a • (1 : V →L[ℂ] V) - 1) * P x = (a - 1) • P x := by
    rw [sub_mul, smul_mul_assoc, one_mul, sub_smul, one_smul]
  rw [e, e]
  have : (1 + (ci x - 1) • P x) * (1 + (c x - 1) • P x) =
      1 + ((ci x - 1) + (c x - 1) + (ci x - 1) * (c x - 1)) • P x := by
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_smul_comm, hP x, add_smul]
    abel
  rw [this, show (ci x - 1) + (c x - 1) + (ci x - 1) * (c x - 1) = 0 by
    linear_combination hc₁ x, zero_smul, add_zero]

include hP hc₁ hc₂

theorem gaugeForm_projConnForm :
    gaugeForm (projGaugeMap P c) (projGaugeMap P ci) (projConnForm P) =
      projConnForm P + shiftForm P c ci := by
  apply conn_injective
  rw [conn_gaugeForm, gaugeConn, gaugeElt_projGaugeMap, gaugeElt_projGaugeMap, conn_projConnForm,
    conn_add, conn_projConnForm, conn_shiftForm]
  exact GradedDifferential.gauge_projConn isGradedDerivation (eps_gaugeElt P)
    (gaugeElt_idem P hP) (scalarEnd_central c) (scalarEnd_central ci) (eps_gaugeElt _)
    (eps_gaugeElt _) (scalarEnd_mul ci c hc₁) (scalarEnd_mul c ci hc₂)

/-- **The even–odd product formula for one projection.** The odd Chern form of
`a = 1 + (c - 1)P` is, up to an exact form, minus the normalized trace of `c⁻¹dc · P · F^k`,
where `F` is the curvature of `P dP - dP P`. -/
theorem oddChernForm_projection_exact (k : ℕ) :
    ∃ γ : SmoothForm I M ℝ (2 * k),
      oddChernForm (projGaugeMap P c) (projGaugeMap P ci) k +
        SmoothForm.mapCoeff (reMul (evenCoefficient (k + 1)))
          (((k + 1 : ℕ) : ℝ) • (trAlg (conn (shiftForm P c ci) *
            curvAlg (projConnForm P) ^ k)) (2 * k + 1)) = mextDerivₗ I (2 * k) γ := by
  have hd := isGradedDerivation (I := I) (M := M) (V := V)
  have he := eps_gaugeElt P
  have hee := gaugeElt_idem P hP
  have hz := scalarEnd_central (I := I) (M := M) (V := V) c
  have hzi := scalarEnd_central (I := I) (M := M) (V := V) ci
  have hεz := eps_gaugeElt (scalarEnd (I := I) (M := M) (V := V) c)
  have hεzi := eps_gaugeElt (scalarEnd (I := I) (M := M) (V := V) ci)
  have h1 := scalarEnd_mul (I := I) (M := M) (V := V) ci c hc₁
  have h2 := scalarEnd_mul (I := I) (M := M) (V := V) c ci hc₂
  obtain ⟨γ, hγ⟩ := oddChernForm_add_transgression_exact (projGaugeMap P c) (projGaugeMap P ci)
    (projGaugeMap_inv P hP c ci hc₁) (projGaugeMap_inv P hP ci c hc₂) (projConnForm P) k
  refine ⟨γ, ?_⟩
  rw [gaugeForm_projConnForm P hP c ci hc₁ hc₂, transgression_perturb] at hγ
  · exact hγ
  · rw [conn_shiftForm]
    exact GradedDifferential.projShift_sq hd he hee hz hzi hεz hεzi h1 h2
      formAlg_two_torsion_free
  · rw [conn_shiftForm, conn_projConnForm]
    exact GradedDifferential.projShift_parallel hd he hee hz hzi hεz hεzi h1 h2
      formAlg_two_torsion_free
  · rw [conn_shiftForm, curvAlg, conn_projConnForm]
    exact GradedDifferential.projShift_curv_comm hd he hee hz hzi hεz hεzi h1 h2
      formAlg_two_torsion_free

end EvenOdd

end CartanDetection
