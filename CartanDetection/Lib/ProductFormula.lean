module
public import CartanDetection.Lib.ShiftDecomposition
public import CartanDetection.Lib.RealClasses
public import CartanDetection.Lib.DetProduct
public import CartanDetection.Lib.OrbitProduct
public import CartanDetection.Lib.ConjClassForms
public import CartanDetection.Lib.JointWeights

/-! The twisted Weyl product formula: the product of the classes `A_j = κ^* ch^odd(ρ_j)` over
the orbit representatives is represented by `det(p₁^* C_{j,l}) · p₂^*(ϑ^1 ⋯ ϑ^s)`, where
`C_{j,l}` is the Chern–Weil form of `∂_{b_l} χ_j` on `G/T_K`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem trS_diag {n : ℕ} (Q : Fin n → V →L[ℂ] V) (htr : ∀ i, trC (Q i) = 1)
    (s : Fin n → FormAlg I M ℂ) : trS (diag I M Q s) = ∑ i, s i := by
  change cS (trAlg (diag I M Q s)) = _
  rw [trAlg_diag Q htr, map_sum]
  exact Finset.sum_congr rfl fun i _ => trS_self (s i)

/-- Right multiplication by a fixed endomorphism. -/
def mulRight (c : V →L[ℂ] V) : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) :=
  (ContinuousLinearMap.mul ℝ (V →L[ℂ] V)).flip c

theorem hom_mul_constElt (n : ℕ) (ψ : SmoothForm I M (V →L[ℂ] V) n) (c : V →L[ℂ] V) :
    hom n ψ * constElt I M c = hom n (SmoothForm.mapCoeff (mulRight c) ψ) := by
  change hom n ψ * hom 0 (SmoothForm.ofFunction (constMap I M c)) = _
  rw [hom_mul_hom]
  refine hom_eq_of_sim (Sim.symm (Sim.of_apply (rfl : n = n + 0) fun x v => ?_))
  rw [SmoothForm.wedgeWith_apply_zero_right, mapCoeff_apply', ofFunction_apply', mulR_apply]
  rfl

theorem reC_mulRight_cplxEnd {n : ℕ} (σ : SmoothForm I M ℂ n) (c : ℂ) (r : ℝ) :
    SmoothForm.mapCoeff reC (SmoothForm.mapCoeff (mulRight (cplxEnd (c * (r : ℂ))))
      (SmoothForm.mapCoeff cplxEnd σ)) = SmoothForm.mapCoeff (reMul c) (r • σ) := by
  rw [mapCoeff_reMul_smul]
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', mapCoeff_apply', mapCoeff_apply', mapCoeff_apply', reC_apply]
  change (σ.1 x v * (c * (r : ℂ) * 1)).re = (c * (r : ℂ) * σ.1 x v).re
  rw [mul_one, mul_comm]

theorem cx_neg (n : ℕ) (α : SmoothForm I M ℝ n) : cx n (-α) = -cx n α := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← cx_add, neg_add_cancel, cx_zero]

theorem conjC_cplxEnd (w : ℂ) : conjC (cplxEnd w) = cplxEnd (starRingEnd ℂ w) := by
  refine ContinuousLinearMap.ext_ring ?_
  rw [conjC_apply, cplxEnd_apply, cplxEnd_apply]
  simp

theorem conjAlg_constElt (c : ℂ →L[ℂ] ℂ) :
    conjAlg (constElt I M c) = constElt I M (conjC c) := by
  change conjAlg (hom 0 (SmoothForm.ofFunction (constMap I M c))) = hom 0 _
  rw [conjAlg_hom]
  congr 1
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', ofFunction_apply', ofFunction_apply']
  rfl

theorem constElt_neg (c : V →L[ℂ] V) : constElt I M (-c) = -constElt I M c :=
  map_neg (constHom (I := I) (M := M)) c

end General

variable {X : SymmetricSpace} (P : Presentation X) (ρ : UnitaryRep P.group)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "IT" => model (WeylBlock.torusModel P)
local notation "IGT" => groupTorusModel P
local notation "IN" => flagTorusModel P
local notation "rk" => finrank ℝ (torusLie P)

/-! ### Realness -/

set_option maxHeartbeats 4000000 in
theorem pull_shiftY_frame (k : ℕ) :
    pullAlg (flagProj P) (flagProj_smooth P) (shiftY P ρ k) =
      trS (conn (bT P ρ) * GradedDifferential.curv dAlg (conn (omT P ρ)) ^ k) := by
  rw [shiftY, pullAlg_trS, map_mul, map_pow, pull_shiftN, pull_curvN,
    conj_pow' (frameRi_mul P ρ) (frameR_mul P ρ), conj_mul (frameRi_mul P ρ), mul_assoc,
    trS_comm _ _ (eps_gaugeElt (frameR P ρ)), mul_assoc, frameRi_mul, mul_one]

set_option maxHeartbeats 4000000 in
/-- The weight decomposition of the scalar trace forms on `G × T_K`. -/
theorem pull_shiftY_weights :
    ∃ μ : Fin (finrank ℂ ρ.V) → Module.Dual ℝ (torusLie P),
      ∀ k, pullAlg (flagProj P) (flagProj_smooth P) (shiftY P ρ k) =
        ∑ i, wB P (μ i) * dAlg (wO P (μ i)) ^ k := by
  let R : torusLie P →ₗ[ℝ] (ρ.V →L[ℂ] ρ.V) := (repD ρ).toLinearMap.comp (torusLie P).subtype
  obtain ⟨b, μ, hμ⟩ := JointWeights.exists_weight_basis R
    (fun u v w => repD_skew ρ (u : P.group.E) v w)
    (fun u u' v => DFunLike.congr_fun (repD_comm P ρ u u' u.prop u'.prop) v)
  refine ⟨μ, fun k => ?_⟩
  have hL : ∀ x, (repD ρ ∘L prT P) x = ∑ i, (weightCoeff P (μ i) x 1) • basisProj b i :=
    fun x => eq_sum_basisProj b _ _ fun i =>
      (hμ i ⟨prT P x, prT_mem P x⟩).trans (by rw [weightCoeff_apply])
  have ho : conn (omT P ρ) =
      diag IGT (P.group.G × TK P) (basisProj b) (fun i => wO P (μ i)) :=
    (congrArg conn (omT_eq P ρ)).trans
      (hom_mapCoeff_eq_diag (basisProj b) (thetaGT P) _ _ hL)
  have hb : conn (bT P ρ) =
      diag IGT (P.group.G × TK P) (basisProj b) (fun i => wB P (μ i)) :=
    (congrArg conn (bT_eq_mapCoeff P ρ)).trans
      (hom_mapCoeff_eq_diag (basisProj b) (varthetaGT P) _ _ hL)
  rw [pull_shiftY_frame, hb, ho, curv_diag _ (basisProj_mul b) (basisProj_sum b),
    diag_pow _ (basisProj_mul b) (basisProj_sum b), ← diag_mul _ (basisProj_mul b),
    trS_diag _ (trC_basisProj b)]
  simp only [curv_wO, Pi.mul_apply]

theorem conjC_weightCoeff (μ : Module.Dual ℝ (torusLie P)) (x : P.group.E) :
    conjC (weightCoeff P μ x) = -weightCoeff P μ x := by
  refine ContinuousLinearMap.ext_ring ?_
  rw [conjC_apply]
  change (starRingEnd ℂ (weightCoeff P μ x 1)) • (1 : ℂ) = -(weightCoeff P μ x 1)
  rw [weightCoeff_apply]
  simp

theorem conjAlg_weight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [IsManifold I₀ ∞ M₀] (W : F →L[ℝ] (ℂ →L[ℂ] ℂ)) (hW : ∀ x, conjC (W x) = -W x)
    (θ : SmoothForm I₀ M₀ F 1) :
    conjAlg (hom 1 (SmoothForm.mapCoeff W θ)) = -hom 1 (SmoothForm.mapCoeff W θ) := by
  rw [conjAlg_hom, ← hom_neg]
  congr 1
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', mapCoeff_apply', hW]
  exact congrArg Neg.neg (mapCoeff_apply' W θ x v).symm

theorem neg_mul_neg_pow {R : Type*} [Ring R] (a x : R) (k : ℕ) :
    -a * (-x) ^ k = (-1) ^ (k + 1) * (a * x ^ k) := by
  have hc : Commute ((-1 : R) ^ k) a := (Commute.neg_one_left a).pow_left k
  rw [neg_pow, pow_succ, ← mul_assoc, neg_mul, hc.symm.eq, mul_neg, mul_one, neg_mul, mul_assoc, neg_mul]

set_option maxHeartbeats 4000000 in
/-- `tr((ρ(κ)⁻¹∇ρ(κ) - ∇) F^k)` is `i^{k+1}` times a real form. -/
theorem conjAlg_shiftY (k : ℕ) :
    conjAlg (shiftY P ρ k) = (-1) ^ (k + 1) * shiftY P ρ k := by
  obtain ⟨μ, hμ⟩ := pull_shiftY_weights P ρ
  apply pullAlg_injective (V := ℂ) (flagProj P) (flagProj_smooth P) (flagProj_surjective P)
    ((flagProj_submersion P).surjective_mfderiv (by simp))
  have h1 : pullAlg (flagProj P) (flagProj_smooth P) (conjAlg (shiftY P ρ k)) =
      conjAlg (pullAlg (flagProj P) (flagProj_smooth P) (shiftY P ρ k)) :=
    pullAlg_mapAlg (flagProj P) (flagProj_smooth P) conjC conjC_mul conjC_one _
  rw [h1, map_mul, map_pow, map_neg, map_one, hμ k, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hB : conjAlg (wB P (μ i)) = -wB P (μ i) :=
    conjAlg_weight _ (conjC_weightCoeff P (μ i)) _
  have hO : conjAlg (wO P (μ i)) = -wO P (μ i) :=
    conjAlg_weight _ (conjC_weightCoeff P (μ i)) _
  rw [map_mul, map_pow, conjAlg_dAlg, hB, hO, map_neg, neg_mul_neg_pow]

theorem conj_traceWeight (k : ℕ) :
    starRingEnd ℂ (traceWeight k) = (-1) ^ (k + 1) * traceWeight k := by
  have hc : starRingEnd ℂ chernScale = -chernScale := by
    have h2 : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [chernScale, map_div₀, Complex.conj_I, h2, Complex.conj_ofReal, neg_div]
  rw [traceWeight, evenCoefficient, map_mul, map_mul, map_pow, hc, neg_pow, Complex.conj_ofReal]
  have hq : starRingEnd ℂ (((((k + 1).factorial : ℚ)⁻¹ : ℚ) : ℂ)) =
      ((((k + 1).factorial : ℚ)⁻¹ : ℚ) : ℂ) := by
    have : ((((k + 1).factorial : ℚ)⁻¹ : ℚ) : ℂ) = (((((k + 1).factorial : ℚ)⁻¹ : ℚ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [this, Complex.conj_ofReal]
  rw [hq]
  ring

set_option maxHeartbeats 4000000 in
/-- The form `λ^{k+1}/k! · tr((ρ(κ)⁻¹∇ρ(κ) - ∇) F^k)` is real. -/
theorem conjAlg_term (k : ℕ) :
    conjAlg (shiftY P ρ k * constElt IN (Flag P × TK P) (cplxEnd (traceWeight k))) =
      shiftY P ρ k * constElt IN (Flag P × TK P) (cplxEnd (traceWeight k)) := by
  rw [map_mul, conjAlg_shiftY, conjAlg_constElt, conjC_cplxEnd, conj_traceWeight]
  rcases Nat.even_or_odd (k + 1) with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_mul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, neg_one_mul, map_neg, constElt_neg, neg_mul_neg]

set_option maxHeartbeats 4000000 in
/-- The complexification of the real representative `conjForm`. -/
theorem cx_conjForm (k : ℕ) :
    cx (2 * k + 1) (conjForm P ρ k) =
      -(shiftY P ρ k * constElt IN (Flag P × TK P) (cplxEnd (traceWeight k))) := by
  have hY : shiftY P ρ k =
      hom (2 * k + 1) (SmoothForm.mapCoeff cplxEnd (shiftTrace P ρ k)) :=
    trS_eq_hom_of_isHom
      (((IsHom.hom (shiftN P ρ)).mul ((IsHom.curvAlg (connN P ρ)).pow k)).cast (by omega))
  have hT : shiftY P ρ k * constElt IN (Flag P × TK P) (cplxEnd (traceWeight k)) =
      hom (2 * k + 1) (SmoothForm.mapCoeff (mulRight (cplxEnd (traceWeight k)))
        (SmoothForm.mapCoeff cplxEnd (shiftTrace P ρ k))) :=
    (congrArg (· * constElt IN (Flag P × TK P) (cplxEnd (traceWeight k))) hY).trans
      (hom_mul_constElt _ _ _)
  have hreal : hom (2 * k + 1) (SmoothForm.mapCoeff conjC
      (SmoothForm.mapCoeff (mulRight (cplxEnd (traceWeight k)))
        (SmoothForm.mapCoeff cplxEnd (shiftTrace P ρ k)))) =
      hom (2 * k + 1) (SmoothForm.mapCoeff (mulRight (cplxEnd (traceWeight k)))
        (SmoothForm.mapCoeff cplxEnd (shiftTrace P ρ k))) :=
    (conjAlg_hom _ _).symm.trans ((congrArg conjAlg hT).symm.trans
      ((conjAlg_term P ρ k).trans hT))
  have hreal' := DirectSum.of_injective (β := EndForms IN (Flag P × TK P) ℂ) (2 * k + 1) hreal
  have hre : SmoothForm.mapCoeff reC (SmoothForm.mapCoeff (mulRight (cplxEnd (traceWeight k)))
      (SmoothForm.mapCoeff cplxEnd (shiftTrace P ρ k))) =
      SmoothForm.mapCoeff (reMul (evenCoefficient (k + 1)))
        (((k + 1 : ℕ) : ℝ) • shiftTrace P ρ k) :=
    reC_mulRight_cplxEnd _ _ _
  exact (cx_neg (2 * k + 1) _).trans (congrArg Neg.neg
    (((congrArg (cx (2 * k + 1)) hre.symm).trans
      (congrArg (hom (2 * k + 1)) (mapCoeff_cxC_reC _ hreal'))).trans hT.symm))

/-! ### The class of the complex form -/

set_option maxHeartbeats 4000000 in
theorem conjZ_eq_sum_cx :
    conjZ P ρ = ∑ k ∈ Finset.range (degreeBound P), cx (2 * k + 1) (conjForm P ρ k) := by
  rw [conjZ, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => (cx_conjForm P ρ k).symm

set_option maxHeartbeats 4000000 in
theorem conjZ_mem : conjZ P ρ ∈ realClosed (I := IN) (M := Flag P × TK P) := by
  rw [conjZ_eq_sum_cx]
  exact Subring.sum_mem _ fun k _ => cx_mem_realClosed (conjForm_spec P ρ k).1

set_option maxHeartbeats 4000000 in
/-- `A = κ^* ch^odd(ρ)` is the class of the complex form `conjZ`. -/
theorem reCl_conjZ :
    reCl (conjZ P ρ) = pullback (conjFamily P) (conjFamily_smooth P) (oddCharacter ρ) := by
  rw [conjZ_eq_sum_cx, reCl_sum _ _ fun k _ => cx_mem_realClosed (conjForm_spec P ρ k).1,
    pullback_conjFamily_eq_sum]
  exact Finset.sum_congr rfl fun k _ => reCl_cx (conjForm_spec P ρ k).1

/-! ### The product formula -/

variable (C : Construction P)

/-- The matrix `(p₁^* C_{j,l})` of Chern–Weil forms of the derivatives `∂_{b_l} χ_j` of the
characters of the orbit representatives. Its determinant represents `p₁^* ch^T(J_G)`. -/
def jacobianMatrix :
    Matrix (Fin (representativeIndices C.orbitComplement).length)
      (Fin (representativeIndices C.orbitComplement).length)
      (Subring.center (FormAlg IN (Flag P × TK P) ℂ)) :=
  Matrix.of fun a l =>
    ⟨pullAlg Prod.fst (fst_smooth P)
      (flagC P (C.reps.get ((representativeIndices C.orbitComplement).get a))
        (l.cast C.orbitRank)),
      pull_flagC_mem_center P _ _⟩

/-- `p₂^*(ϑ^1 ⋯ ϑ^s)`. -/
def torusVolume : FormAlg IN (Flag P × TK P) ℂ :=
  (List.ofFn fun l : Fin (representativeIndices C.orbitComplement).length =>
    XN P (l.cast C.orbitRank)).prod

set_option maxHeartbeats 4000000 in
/-- The product of the forms representing the `A_j` is `det(p₁^*C) · p₂^*(ϑ^1 ⋯ ϑ^s)`. -/
theorem prod_conjZ :
    ((representativeIndices C.orbitComplement).map fun i => conjZ P (C.reps.get i)).prod =
      ((jacobianMatrix P C).det : FormAlg IN (Flag P × TK P) ℂ) * torusVolume P C := by
  have h := prod_sum_mul_eq_det
    (fun l : Fin (representativeIndices C.orbitComplement).length => XN P (l.cast C.orbitRank))
    (jacobianMatrix P C) (fun i j => XN_anticomm P _ _) (fun i => XN_sq P _)
  refine Eq.trans ?_ h
  conv_lhs => rw [← List.ofFn_get (representativeIndices C.orbitComplement)]
  rw [List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun a => ?_))
  change conjZ P (C.reps.get ((representativeIndices C.orbitComplement).get a)) = _
  rw [conjZ_eq]
  exact (Equiv.sum_comp (finCongr C.orbitRank) _).symm

set_option maxHeartbeats 4000000 in
/-- **The product formula.** `∏_{j ∈ I} A_j` is the class of
`det(p₁^* C_{j,l}) · p₂^*(ϑ^1 ⋯ ϑ^s)`. -/
theorem prod_conjClass :
    ((representativeIndices C.orbitComplement).map (conjClass P C)).prod =
      reCl (((jacobianMatrix P C).det : FormAlg IN (Flag P × TK P) ℂ) * torusVolume P C) := by
  rw [← prod_conjZ, reCl_list_prod _ fun z hz => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
    exact conjZ_mem P _, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  exact (reCl_conjZ P (C.reps.get i)).symm

set_option maxHeartbeats 4000000 in
/-- The twisted Weyl pullback of the product of odd characters, with the product formula
inserted. -/
theorem pullback_prod_twistedWeyl_signEq' :
    SignEq (pullback (twistedWeylMap P).val (twistedWeyl_smooth P)
        (C.reps.map oddCharacter).prod)
      (((2 ^ C.datum.count : ℕ) : deRhamAlgebra IN (Flag P × TK P)) *
        (reCl (((jacobianMatrix P C).det : FormAlg IN (Flag P × TK P) ℂ) * torusVolume P C) *
          ((List.finRange C.datum.count).map fun j => baseClass P C (C.orbitComplement j)).prod)) := by
  rw [← prod_conjClass]
  exact pullback_prod_twistedWeyl_signEq P C

end CartanDetection
