module
public import CartanDetection.Lib.ProductFormula
public import CartanDetection.Lib.ShiftDecomposition
public import CartanDetection.Lib.JointWeights

/-! The entries `C_l` of the Jacobian matrix through the weights: pulled back to `G`,
`C_l = ∑_μ μ(b_l)/2π · exp(i/2π · F_μ)`, the sum over the weights `μ` of `ρ|_{T_K}`, where
`F_μ = d(iμ(pr_𝔱 θ))` is the curvature of the line bundle of `μ`. This is the Chern–Weil form of
`∂_{b_l} χ_ρ`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff InnerProductSpace
namespace CartanDetection

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem scalar_one_form_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : F →L[ℝ] (ℂ →L[ℂ] ℂ)) (θ : SmoothForm I M F 1) :
    hom 1 (SmoothForm.mapCoeff W θ) * hom 1 (SmoothForm.mapCoeff W θ) = 0 := by
  have h := hom_anticomm_of_commute odd_one odd_one (SmoothForm.mapCoeff W θ)
    (SmoothForm.mapCoeff W θ) fun x v w => endC_comm _ _
  exact formAlg_two_torsion_free _ (by
    nth_rewrite 1 [h]
    exact neg_add_cancel _)

theorem cplxEnd_mul (a b : ℂ) : cplxEnd a * cplxEnd b = cplxEnd (a * b) := by
  refine ContinuousLinearMap.ext_ring ?_
  change cplxEnd a (cplxEnd b 1) = cplxEnd (a * b) 1
  rw [cplxEnd_apply, cplxEnd_apply]
  change a • b = a * b
  rfl

theorem scal_constElt_mul (c : ℂ) (Q : V →L[ℂ] V) :
    scal I M V (constElt I M (cplxEnd c)) * constElt I M Q = constElt I M (c • Q) := by
  have h : scal I M V (constElt I M (cplxEnd c)) = constElt I M (c • (1 : V →L[ℂ] V)) := by
    change mapAlg scalarCoeff scalarCoeff_mul scalarCoeff_one
      (hom 0 (SmoothForm.ofFunction (constMap I M (cplxEnd c)))) = hom 0 _
    rw [mapAlg_hom]
    congr 1
    apply Subtype.ext
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [mapCoeff_apply', ofFunction_apply', ofFunction_apply']
    change scalarCoeff (cplxEnd c) = _
    rw [scalarCoeff_apply, cplxEnd_apply]
    rfl
  rw [h, constElt_mul, smul_mul_assoc, one_mul]

theorem constElt_mem_center (c : ℂ →L[ℂ] ℂ) :
    constElt I M c ∈ Subring.center (FormAlg I M ℂ) :=
  IsHom.mem_center (m := 0) (IsHom.hom (n := 0) (SmoothForm.ofFunction (constMap I M c)))

end General

variable {X : SymmetricSpace} (P : Presentation X) (ρ : UnitaryRep P.group)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "rk" => finrank ℝ (torusLie P)
local notation "RG" => FormAlg IG P.group.G ℂ

/-- The connection form `iμ(pr_𝔱 θ)` of the line bundle of the weight `μ`, on `G`. -/
def weightConn (μ : Module.Dual ℝ (torusLie P)) : RG :=
  hom 1 (SmoothForm.mapCoeff (weightCoeff P μ) (mcGroup P))

theorem curv_weightConn (μ : Module.Dual ℝ (torusLie P)) :
    GradedDifferential.curv dAlg (weightConn P μ) = dAlg (weightConn P μ) := by
  rw [GradedDifferential.curv, weightConn, scalar_one_form_sq, add_zero]

/-- The Chern character form `exp(i/2π · F_μ)` of the weight `μ`, on `G`. -/
def chWeight (μ : Module.Dual ℝ (torusLie P)) : RG :=
  ∑ k ∈ Finset.range (degreeBound P),
    constElt IG P.group.G (cplxEnd (evenCoefficient k)) * dAlg (weightConn P μ) ^ k

/-! ### The frame `ρ(g)` on `G` -/

theorem pull_flagB_G (l : Fin rk) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (hom 0 (flagB P ρ l)) =
      gaugeElt (repGauge P ρ) *
        constElt IG P.group.G (repD ρ ((torusBasis P l : torusLie P) : P.group.E)) *
        gaugeElt (repGaugeInv P ρ) := by
  have h2 : pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
      (hom 0 (flagB P ρ l)) =
      gaugeElt (adEndG P ρ ((torusBasis P l : torusLie P) : P.group.E)) :=
    (pullAlg_hom _ _ 0 _).trans (congrArg (hom 0) (mpullback_flagB P ρ l))
  rw [h2, gaugeElt_mul_gaugeElt, gaugeElt_mul_gaugeElt]
  rfl

theorem pull_curvFlag_G :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        (curvAlg (canonicalFormFlag P ρ)) =
      gaugeElt (repGauge P ρ) * GradedDifferential.curv dAlg (conn (leftForm P ρ (prT P))) *
        gaugeElt (repGaugeInv P ρ) := by
  have hd := isGradedDerivation (I := IG) (M := P.group.G) (V := ρ.V)
  refine (pullAlg_curv _ _ _).trans ?_
  rw [pullAlg_conn, mpullback_canonicalFormFlag, conn_canonicalFormG]
  exact GradedDifferential.curv_gauge hd (eps_conn _) (eps_gaugeElt (repGaugeInv P ρ))
    (eps_gaugeElt (repGauge P ρ)) (repGauge_mul_inv P ρ) (repGaugeInv_mul P ρ)

theorem pull_flagTr_G (l : Fin rk) (k : ℕ) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (flagTr P ρ l k) =
      trS (constElt IG P.group.G (repD ρ ((torusBasis P l : torusLie P) : P.group.E)) *
        GradedDifferential.curv dAlg (conn (leftForm P ρ (prT P))) ^ k) := by
  rw [flagTr, pullAlg_trS, map_mul, map_pow, pull_flagB_G, pull_curvFlag_G,
    conj_pow' (repGaugeInv_mul P ρ) (repGauge_mul_inv P ρ), conj_mul (repGaugeInv_mul P ρ),
    mul_assoc, trS_comm _ _ (eps_gaugeElt (repGauge P ρ)), mul_assoc, repGaugeInv_mul, mul_one]

/-! ### The weights -/

theorem weight_scalar (m : ℝ) (k : ℕ) :
    -(Complex.I * (m : ℂ) * traceWeight k) =
      ((m / (2 * Real.pi) : ℝ) : ℂ) * evenCoefficient k := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [traceWeight, evenCoefficient, evenCoefficient, chernScale, pow_succ]
  push_cast
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

set_option maxHeartbeats 4000000 in
/-- **The entries of the Jacobian matrix through the weights.** In a basis of weight vectors of
`ρ|_{T_K}` with weights `μ_i`, the form `C_l` pulled back to `G` is
`∑_i μ_i(b_l)/2π · exp(i/2π · F_{μ_i})`. -/
theorem pull_flagC_weights :
    ∃ (b : Basis (Fin (finrank ℂ ρ.V)) ℂ ρ.V)
      (μ : Fin (finrank ℂ ρ.V) → Module.Dual ℝ (torusLie P)),
      (∀ i (u : torusLie P), repD ρ (u : P.group.E) (b i) = (Complex.I * (μ i u : ℂ)) • b i) ∧
      ∀ l, pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (flagC P ρ l) =
        ∑ i, constElt IG P.group.G
            (cplxEnd (((μ i (torusBasis P l) / (2 * Real.pi) : ℝ) : ℂ))) *
          chWeight P (μ i) := by
  let R : torusLie P →ₗ[ℝ] (ρ.V →L[ℂ] ρ.V) := (repD ρ).toLinearMap.comp (torusLie P).subtype
  obtain ⟨b, μ, hμ⟩ := JointWeights.exists_weight_basis R
    (fun u v w => repD_skew ρ (u : P.group.E) v w)
    (fun u u' v => DFunLike.congr_fun (repD_comm P ρ u u' u.prop u'.prop) v)
  refine ⟨b, μ, hμ, fun l => ?_⟩
  have hL : ∀ x, (repD ρ ∘L prT P) x = ∑ i, (weightCoeff P (μ i) x 1) • basisProj b i :=
    fun x => eq_sum_basisProj b _ _ fun i =>
      (hμ i ⟨prT P x, prT_mem P x⟩).trans (by rw [weightCoeff_apply])
  have ho : conn (leftForm P ρ (prT P)) =
      diag IG P.group.G (basisProj b) (fun i => weightConn P (μ i)) :=
    (congrArg conn (leftForm_eq P ρ (prT P))).trans
      (hom_mapCoeff_eq_diag (basisProj b) (mcGroup P) _ _ hL)
  have hD : constElt IG P.group.G (repD ρ ((torusBasis P l : torusLie P) : P.group.E)) =
      diag IG P.group.G (basisProj b) (fun i => constElt IG P.group.G
        (cplxEnd (Complex.I * (μ i (torusBasis P l) : ℂ)))) := by
    rw [eq_sum_basisProj b (repD ρ ((torusBasis P l : torusLie P) : P.group.E)) _
      (fun i => hμ i (torusBasis P l)), constElt_sum]
    exact Finset.sum_congr rfl fun i _ => (scal_constElt_mul _ _).symm
  have hT (k : ℕ) : pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
      (flagTr P ρ l k) = ∑ i, constElt IG P.group.G
        (cplxEnd (Complex.I * (μ i (torusBasis P l) : ℂ))) * dAlg (weightConn P (μ i)) ^ k := by
    rw [pull_flagTr_G, hD, ho, curv_diag _ (basisProj_mul b) (basisProj_sum b),
      diag_pow _ (basisProj_mul b) (basisProj_sum b), ← diag_mul _ (basisProj_mul b),
      trS_diag _ (trC_basisProj b)]
    simp only [curv_weightConn, Pi.mul_apply]
  have hc (k : ℕ) : pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
      (constElt IF (Flag P) (cplxEnd (traceWeight k))) =
      constElt IG P.group.G (cplxEnd (traceWeight k)) :=
    (pullAlg_gaugeElt _ _ _).trans (gaugeElt_congr fun _ => rfl)
  rw [flagC, map_neg, map_sum, ← Finset.sum_neg_distrib]
  simp only [chWeight, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, hT, hc, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, (Subring.mem_center_iff.mp (constElt_mem_center _)) (dAlg (weightConn P (μ i)) ^ k),
    ← mul_assoc, ← mul_assoc, constElt_mul, constElt_mul, cplxEnd_mul, cplxEnd_mul, ← neg_mul,
    ← constElt_neg, ← map_neg, weight_scalar]

end CartanDetection
