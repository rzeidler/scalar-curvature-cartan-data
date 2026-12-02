module
public import CartanDetection.Lib.WeightTransgression
public import CartanDetection.Lib.DiagonalForms
public import CartanDetection.Lib.JointWeights
public import CartanDetection.Lib.FullAction
public import CartanDetection.Lib.LeftInvariantLog

/-! The weight decomposition of the trace form `tr(ρ(t)⁻¹dρ(t) · F^k)` on `G × T_K`: in a basis
of weight vectors of `ρ|_{T_K}` it is the sum over the weights `μ` of the scalar forms
`β_μ · F_μ^k`, where `β_μ = iμ(ϑ)` for the Maurer–Cartan form `ϑ` of `T_K` and `F_μ` is the
curvature of `iμ(pr_𝔱 θ)`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff InnerProductSpace
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X) (ρ : UnitaryRep P.group)

local notation "IG" => model P.group.E
local notation "IT" => model (WeylBlock.torusModel P)
local notation "IGT" => groupTorusModel P
local notation "A" => ρ.V →L[ℂ] ρ.V

/-! ### Maurer–Cartan forms -/

/-- The torus `T_K` as a compact Lie group. -/
def torusCL : CompactLie where
  E := WeylBlock.torusModel P
  G := TK P

/-- The Maurer–Cartan form of `G`. -/
def mcGroup : SmoothForm IG P.group.G P.group.E 1 :=
  ⟨leftInvariantForm P.group
      (ContinuousAlternatingMap.ofSubsingleton ℝ P.group.E P.group.E (0 : Fin 1)
        (ContinuousLinearMap.id ℝ P.group.E)),
    (leftInvariantForm_smooth _ _).mem_smoothBundleForms⟩

/-- The Maurer–Cartan form of `T_K`, with values in `𝔤`. -/
def mcTorus : SmoothForm IT (TK P) P.group.E 1 :=
  ⟨leftInvariantForm (torusCL P)
      (ContinuousAlternatingMap.ofSubsingleton ℝ (WeylBlock.torusModel P) P.group.E (0 : Fin 1)
        (torusIncl P)),
    (leftInvariantForm_smooth (torusCL P) _).mem_smoothBundleForms⟩

/-- The Maurer–Cartan form of `G` on `G × T_K`. -/
def thetaGT : SmoothForm IGT (P.group.G × TK P) P.group.E 1 :=
  SmoothForm.mpullback Prod.fst (gfst_smooth P) (mcGroup P)

/-- The Maurer–Cartan form of `T_K` on `G × T_K`. -/
def varthetaGT : SmoothForm IGT (P.group.G × TK P) P.group.E 1 :=
  SmoothForm.mpullback Prod.snd (gsnd_smooth P) (mcTorus P)

theorem leftForm_eq (L : P.group.E →L[ℝ] P.group.E) :
    leftForm P ρ L = SmoothForm.mapCoeff (repD ρ ∘L L) (mcGroup P) := by
  apply Subtype.ext
  funext g
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply']
  rfl

theorem omT_eq : omT P ρ = SmoothForm.mapCoeff (repD ρ ∘L prT P) (thetaGT P) :=
  (congrArg (SmoothForm.mpullback Prod.fst (gfst_smooth P)) (leftForm_eq P ρ (prT P))).trans
    (SmoothForm.mpullback_mapCoeff _ _ _ _)

theorem mcTorus_mem (t : TK P) (w : Fin 1 → TangentSpace IT t) :
    (mcTorus P).1 t w ∈ torusLie P := by
  rw [torusLie_eq_range]
  exact ⟨_, rfl⟩

set_option maxHeartbeats 2000000 in
theorem bT_eq_mapCoeff : bT P ρ = SmoothForm.mapCoeff (repD ρ ∘L prT P) (varthetaGT P) := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply']
  change (SmoothForm.mpullback Prod.snd (gsnd_smooth P)
    (logDerivative (torusRep P ρ) (torusRepInv P ρ))).1 x v = repD ρ (prT P
      ((SmoothForm.mpullback Prod.snd (gsnd_smooth P) (mcTorus P)).1 x v))
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  refine (mpullback_apply Prod.snd (logDerivative (torusRep P ρ) (torusRepInv P ρ)).1 x v).trans ?_
  refine (logDerivative_hom_apply (torusHom P ρ) (torusHom_smooth P ρ) x.2 _).trans ?_
  refine (repD_torusIncl P ρ _).trans ?_
  refine congrArg (repD ρ) (Eq.symm ?_)
  refine (congrArg (prT P) (mpullback_apply Prod.snd (mcTorus P).1 x v)).trans ?_
  exact prT_of_mem P _ (mcTorus_mem P _ _)

/-! ### Weights -/

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold in
/-- The differential of a unitary representation is skew-adjoint. -/
theorem repD_skew {H₀ : CompactLie} (τ : UnitaryRep H₀) (a : H₀.E) (v w : τ.V) :
    ⟪repD τ a v, w⟫_ℂ = -⟪v, repD τ a w⟫_ℂ := by
  let γ (t : ℝ) : H₀.G := mulInvariantExp (I := model H₀.E) (G := H₀.G) (t • a)
  have hd : HasDerivAt (fun t => τ.act (γ t)) (repD τ a) 0 :=
    ((τ.smooth.mdifferentiable (by simp) 1).hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero
      a)
  have hγ0 : γ 0 = 1 := by simp only [γ, zero_smul]; exact mulInvariantExp_zero
  exact skew_of_unitary_curve (fun t => τ.act (γ t)) (repD τ a) hd
    (by change τ.act (γ 0) = 1; rw [hγ0, map_one]) (fun t x y => τ.unitary (γ t) x y) v w

/-- The coefficient map `x ↦ iμ(pr_𝔱 x)` of a weight. -/
def weightCoeff (μ : Module.Dual ℝ (torusLie P)) : P.group.E →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).restrictScalars ℝ) ∘L
    ((Complex.I • Complex.ofRealCLM) ∘L
      ((LinearMap.toContinuousLinearMap μ) ∘L
        ((prT P).codRestrict (torusLie P) (prT_mem P))))

theorem weightCoeff_apply (μ : Module.Dual ℝ (torusLie P)) (x : P.group.E) :
    weightCoeff P μ x 1 = Complex.I * (μ ⟨prT P x, prT_mem P x⟩ : ℂ) := by
  change (Complex.I • ((μ ⟨prT P x, prT_mem P x⟩ : ℝ) : ℂ)) • (1 : ℂ) = _
  rw [smul_eq_mul, smul_eq_mul, mul_one]

/-- The scalar connection form `iμ(pr_𝔱 θ)` on `G × T_K`. -/
def wO (μ : Module.Dual ℝ (torusLie P)) : FormAlg IGT (P.group.G × TK P) ℂ :=
  hom 1 (SmoothForm.mapCoeff (weightCoeff P μ) (thetaGT P))

/-- The scalar form `iμ(ϑ)` on `G × T_K`, for the Maurer–Cartan form `ϑ` of `T_K`. -/
def wB (μ : Module.Dual ℝ (torusLie P)) : FormAlg IGT (P.group.G × TK P) ℂ :=
  hom 1 (SmoothForm.mapCoeff (weightCoeff P μ) (varthetaGT P))

set_option maxHeartbeats 2000000 in
/-- The weight decomposition of the trace forms. -/
theorem weightForm_weights :
    ∃ (b : Basis (Fin (finrank ℂ ρ.V)) ℂ ρ.V)
      (μ : Fin (finrank ℂ ρ.V) → Module.Dual ℝ (torusLie P)),
      (∀ i (u : torusLie P), repD ρ (u : P.group.E) (b i) = (Complex.I * (μ i u : ℂ)) • b i) ∧
      ∀ k, weightForm P ρ k =
        (∑ i, trAlg (wB P (μ i) * GradedDifferential.curv dAlg (wO P (μ i)) ^ k)) (2 * k + 1) := by
  let R : torusLie P →ₗ[ℝ] A := (repD ρ).toLinearMap.comp (torusLie P).subtype
  obtain ⟨b, μ, hμ⟩ := JointWeights.exists_weight_basis R
    (fun u v w => repD_skew ρ (u : P.group.E) v w)
    (fun u u' v => DFunLike.congr_fun (repD_comm P ρ u u' u.prop u'.prop) v)
  refine ⟨b, μ, hμ, fun k => ?_⟩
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
  rw [weightForm, hb, ho, curv_diag _ (basisProj_mul b) (basisProj_sum b),
    diag_pow _ (basisProj_mul b) (basisProj_sum b), ← diag_mul _ (basisProj_mul b),
    trAlg_diag _ (trC_basisProj b)]
  rfl

theorem endC_comm (a b : ℂ →L[ℂ] ℂ) : a * b = b * a := by
  refine ContinuousLinearMap.ext_ring ?_
  change a (b 1) = b (a 1)
  have ha : a (b 1) = b 1 * a 1 := by
    conv_lhs => rw [show b 1 = b 1 • (1 : ℂ) by simp, map_smul, smul_eq_mul]
  have hb : b (a 1) = a 1 * b 1 := by
    conv_lhs => rw [show a 1 = a 1 • (1 : ℂ) by simp, map_smul, smul_eq_mul]
  rw [ha, hb, mul_comm]

theorem wO_sq (μ : Module.Dual ℝ (torusLie P)) : wO P μ * wO P μ = 0 := by
  have h := hom_anticomm_of_commute odd_one odd_one
    (SmoothForm.mapCoeff (weightCoeff P μ) (thetaGT P))
    (SmoothForm.mapCoeff (weightCoeff P μ) (thetaGT P)) fun x v w => endC_comm _ _
  change wO P μ * wO P μ = -(wO P μ * wO P μ) at h
  exact formAlg_two_torsion_free _ (by
    nth_rewrite 1 [h]
    exact neg_add_cancel _)

/-- The curvature of the scalar connection `iμ(pr_𝔱 θ)` is its differential. -/
theorem curv_wO (μ : Module.Dual ℝ (torusLie P)) :
    GradedDifferential.curv dAlg (wO P μ) = dAlg (wO P μ) := by
  rw [GradedDifferential.curv, wO_sq, add_zero]

/-- The weight decomposition: `tr(ρ(t)⁻¹dρ(t) F^k) = ∑_μ iμ(ϑ) · (d(iμ(pr_𝔱 θ)))^k`. -/
theorem weightForm_weights' :
    ∃ (b : Basis (Fin (finrank ℂ ρ.V)) ℂ ρ.V)
      (μ : Fin (finrank ℂ ρ.V) → Module.Dual ℝ (torusLie P)),
      (∀ i (u : torusLie P), repD ρ (u : P.group.E) (b i) = (Complex.I * (μ i u : ℂ)) • b i) ∧
      ∀ k, weightForm P ρ k =
        (∑ i, trAlg (wB P (μ i) * dAlg (wO P (μ i)) ^ k)) (2 * k + 1) := by
  obtain ⟨b, μ, hμ, h⟩ := weightForm_weights P ρ
  refine ⟨b, μ, hμ, fun k => ?_⟩
  rw [h k]
  simp only [curv_wO]

end CartanDetection
