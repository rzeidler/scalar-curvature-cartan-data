module
public import CartanDetection.Lib.ScalarTrace
public import CartanDetection.Lib.WeightDecomposition

/-! The basis expansion of the shift form on `G/T_K × T_K`:
`ρ(κ)⁻¹∇ρ(κ) - ∇ = ∑_l p₂^*ϑ^l · p₁^*B_l`, where `ϑ^l` are the coordinates of the Maurer–Cartan
form of `T_K` in a basis `b_l` of its Lie algebra and `B_l` is the endomorphism
`ρ(g) dρ(b_l) ρ(g)⁻¹` of the homogeneous bundle over `G/T_K`. Consequently the trace forms are
`∑_l p₂^*ϑ^l · p₁^* tr(B_l F^k)`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X) (ρ : UnitaryRep P.group)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "IT" => model (WeylBlock.torusModel P)
local notation "IGT" => groupTorusModel P
local notation "IN" => flagTorusModel P
local notation "A" => ρ.V →L[ℂ] ρ.V
local notation "rk" => finrank ℝ (torusLie P)

/-! ### Coordinates on the Lie algebra of the torus -/

/-- The chosen basis of `Lie(T_K)`. -/
def torusBasis : Basis (Fin rk) ℝ (torusLie P) := Module.finBasis ℝ (torusLie P)

/-- The `l`-th coordinate of the projection to `Lie(T_K)`. -/
def torusCoord (l : Fin rk) : P.group.E →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap ((torusBasis P).coord l)) ∘L
    ((prT P).codRestrict (torusLie P) (prT_mem P))

theorem prT_eq_sum (x : P.group.E) :
    prT P x = ∑ l, torusCoord P l x • ((torusBasis P l : torusLie P) : P.group.E) := by
  have h := (torusBasis P).sum_repr ⟨prT P x, prT_mem P x⟩
  have h2 := congrArg (Subtype.val : torusLie P → P.group.E) h
  rw [Submodule.coe_sum] at h2
  exact h2.symm

/-- The same coordinate as a scalar endomorphism. -/
def coordC (l : Fin rk) : P.group.E →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  cplxEnd ∘L (Complex.ofRealCLM ∘L torusCoord P l)

theorem coordC_apply (l : Fin rk) (x : P.group.E) :
    coordC P l x 1 = (torusCoord P l x : ℂ) := cplxEnd_apply _

/-- The coordinate `ϑ^l` of the Maurer–Cartan form of `T_K`, as a scalar form. -/
def XT (l : Fin rk) : FormAlg IT (TK P) ℂ :=
  hom 1 (SmoothForm.mapCoeff (coordC P l) (mcTorus P))

/-- `p₂^* ϑ^l` on `G/T_K × T_K`. -/
def XN (l : Fin rk) : FormAlg IN (Flag P × TK P) ℂ :=
  pullAlg Prod.snd (snd_smooth P) (XT P l)

/-- `ϑ^l` on `G × T_K`. -/
def XG (l : Fin rk) : FormAlg IGT (P.group.G × TK P) ℂ :=
  hom 1 (SmoothForm.mapCoeff (coordC P l) (varthetaGT P))

set_option maxHeartbeats 2000000 in
theorem pull_XN (l : Fin rk) :
    pullAlg (flagProj P) (flagProj_smooth P) (XN P l) = XG P l :=
  (pullAlg_pullAlg Prod.snd (snd_smooth P) (flagProj P) (flagProj_smooth P) (XT P l)).trans
    ((pullAlg_congr_fun (funext fun _ => rfl) _ (gsnd_smooth P) (XT P l)).trans
      ((pullAlg_hom Prod.snd (gsnd_smooth P) 1 _).trans
        (congrArg (hom 1) (SmoothForm.mpullback_mapCoeff _ _ _ _))))

set_option maxHeartbeats 2000000 in
theorem XN_anticomm (l m : Fin rk) : XN P l * XN P m = -(XN P m * XN P l) := by
  have h : XT P l * XT P m = -(XT P m * XT P l) :=
    hom_anticomm_of_commute odd_one odd_one
      (SmoothForm.mapCoeff (coordC P l) (mcTorus P))
      (SmoothForm.mapCoeff (coordC P m) (mcTorus P)) fun x v w => endC_comm _ _
  exact (map_mul (pullAlg Prod.snd (snd_smooth P)) _ _).symm.trans
    ((congrArg (pullAlg Prod.snd (snd_smooth P)) h).trans
      ((map_neg (pullAlg Prod.snd (snd_smooth P)) _).trans
        (congrArg Neg.neg (map_mul (pullAlg Prod.snd (snd_smooth P)) _ _))))

theorem XN_sq (l : Fin rk) : XN P l * XN P l = 0 :=
  formAlg_two_torsion_free _ (by
    nth_rewrite 1 [XN_anticomm P l l]
    exact neg_add_cancel _)

/-! ### The shift on `G × T_K` -/

set_option maxHeartbeats 2000000 in
/-- `ρ(t)⁻¹dρ(t) = ∑_l ϑ^l dρ(b_l)`. -/
theorem conn_bT_eq :
    conn (bT P ρ) = ∑ l, scal IGT (P.group.G × TK P) ρ.V (XG P l) *
      constElt IGT (P.group.G × TK P) (repD ρ ((torusBasis P l : torusLie P) : P.group.E)) := by
  have hL : ∀ x, (repD ρ ∘L prT P) x =
      ∑ l, (coordC P l x 1) • repD ρ ((torusBasis P l : torusLie P) : P.group.E) := fun x => by
    change repD ρ (prT P x) = _
    rw [prT_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coordC_apply, map_smul, Complex.coe_smul]
  exact (congrArg conn (bT_eq_mapCoeff P ρ)).trans
    (hom_mapCoeff_eq_diag (fun l => repD ρ ((torusBasis P l : torusLie P) : P.group.E))
      (varthetaGT P) _ (coordC P) hL)

/-! ### The endomorphisms `B_l` -/

/-- `g ↦ ρ(g) dρ(b) ρ(g)⁻¹` on `G`. -/
def adEndG (b : P.group.E) : EndMap IG P.group.G ρ.V :=
  EndMap.mul (EndMap.mul (repGauge P ρ) (constMap IG P.group.G (repD ρ b))) (repGaugeInv P ρ)

theorem adEndG_isBasic (b : P.group.E) (hb : b ∈ torusLie P) :
    RoughForm.IsBasic (I := IG) IF (QuotientGroup.mk : P.group.G → Flag P)
      (SmoothForm.ofFunction (adEndG P ρ b)).1 := by
  refine isBasic_mk P _ fun g s v w _ => ?_
  rw [ofFunction_apply', ofFunction_apply']
  change ρ.act g * repD ρ b * ρ.act g⁻¹ = ρ.act (g * s) * repD ρ b * ρ.act (g * s)⁻¹
  have hs : ρ.act (s : P.group.G) * ρ.act (s : P.group.G)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [map_mul, mul_inv_rev, map_mul, mul_assoc (ρ.act g) (ρ.act (s : P.group.G)),
    act_comm_repD P ρ s b hb]
  simp only [mul_assoc]
  rw [← mul_assoc (ρ.act (s : P.group.G)) (ρ.act (s : P.group.G)⁻¹), hs, one_mul]

/-- The endomorphism `B_l` of the homogeneous bundle over `G/T_K`. -/
def flagB (l : Fin rk) : SmoothForm IF (Flag P) A 0 :=
  SmoothForm.descendedForm (quotient_submersion P) QuotientGroup.mk_surjective
    (SmoothForm.ofFunction (adEndG P ρ ((torusBasis P l : torusLie P) : P.group.E)))
    (adEndG_isBasic P ρ _ (torusBasis P l).prop)

theorem mpullback_flagB (l : Fin rk) :
    SmoothForm.mpullback (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (flagB P ρ l) =
      SmoothForm.ofFunction (adEndG P ρ ((torusBasis P l : torusLie P) : P.group.E)) :=
  SmoothForm.mpullback_descendedForm

/-- `p₁^* B_l` on `G/T_K × T_K`. -/
def BN (l : Fin rk) : FormAlg IN (Flag P × TK P) ρ.V :=
  pullAlg Prod.fst (fst_smooth P) (hom 0 (flagB P ρ l))

set_option maxHeartbeats 2000000 in
theorem pull_BN (l : Fin rk) :
    pullAlg (flagProj P) (flagProj_smooth P) (BN P ρ l) =
      gaugeElt (frameR P ρ) *
        constElt IGT (P.group.G × TK P) (repD ρ ((torusBasis P l : torusLie P) : P.group.E)) *
        gaugeElt (frameRi P ρ) := by
  have h1 : pullAlg (flagProj P) (flagProj_smooth P) (BN P ρ l) =
      pullAlg Prod.fst (gfst_smooth P) (pullAlg (QuotientGroup.mk : P.group.G → Flag P)
        (mk_smooth P) (hom 0 (flagB P ρ l))) :=
    (pullAlg_pullAlg Prod.fst (fst_smooth P) (flagProj P) (flagProj_smooth P) _).trans
      ((pullAlg_congr_fun (funext fun _ => rfl) _ ((mk_smooth P).comp (gfst_smooth P)) _).trans
        (pullAlg_pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) Prod.fst
          (gfst_smooth P) _).symm)
  have h2 : pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
      (hom 0 (flagB P ρ l)) =
      gaugeElt (adEndG P ρ ((torusBasis P l : torusLie P) : P.group.E)) :=
    (pullAlg_hom _ _ 0 _).trans (congrArg (hom 0) (mpullback_flagB P ρ l))
  rw [h1, h2, pullAlg_gaugeElt, gaugeElt_mul_gaugeElt, gaugeElt_mul_gaugeElt]
  exact gaugeElt_congr fun x => rfl

/-! ### The shift on `G/T_K × T_K` -/

set_option maxHeartbeats 4000000 in
/-- `ρ(κ)⁻¹∇ρ(κ) - ∇ = ∑_l p₂^*ϑ^l · p₁^*B_l`. -/
theorem conn_shiftN_eq :
    conn (shiftN P ρ) = ∑ l, scal IN (Flag P × TK P) ρ.V (XN P l) * BN P ρ l := by
  apply pullFlag_injective P ρ
  rw [pull_shiftN, map_sum, conn_bT_eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hs : pullAlg (flagProj P) (flagProj_smooth P) (scal IN (Flag P × TK P) ρ.V (XN P l)) =
      scal IGT (P.group.G × TK P) ρ.V (XG P l) :=
    (pullAlg_mapAlg (flagProj P) (flagProj_smooth P) scalarCoeff scalarCoeff_mul
      scalarCoeff_one (XN P l)).trans (congrArg _ (pull_XN P l))
  rw [map_mul, hs, pull_BN, ← mul_assoc (gaugeElt (frameR P ρ)),
    ← scal_gaugeElt_comm (XG P l) (frameR P ρ)]
  simp only [mul_assoc]

/-- The scalar trace `tr((ρ(κ)⁻¹∇ρ(κ) - ∇) F^k)`. -/
def shiftY (k : ℕ) : FormAlg IN (Flag P × TK P) ℂ :=
  trS (conn (shiftN P ρ) * curvAlg (connN P ρ) ^ k)

/-- `tr(B_l F^k)` on `G/T_K`. -/
def flagTr (l : Fin rk) (k : ℕ) : FormAlg IF (Flag P) ℂ :=
  trS (hom 0 (flagB P ρ l) * curvAlg (canonicalFormFlag P ρ) ^ k)

set_option maxHeartbeats 2000000 in
theorem pull_flagTr (l : Fin rk) (k : ℕ) :
    pullAlg Prod.fst (fst_smooth P) (flagTr P ρ l k) =
      trS (BN P ρ l * curvAlg (connN P ρ) ^ k) := by
  rw [flagTr, pullAlg_trS, map_mul, map_pow]
  congr 3
  exact (pullAlg_curv _ _ _).trans (congrArg _ (pullAlg_conn _ _ _))

set_option maxHeartbeats 2000000 in
theorem shiftY_eq (k : ℕ) :
    shiftY P ρ k = ∑ l, XN P l * pullAlg Prod.fst (fst_smooth P) (flagTr P ρ l k) := by
  rw [shiftY, conn_shiftN_eq, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, trS_scal_mul, pull_flagTr]

theorem flagTr_isHom (l : Fin rk) (k : ℕ) : IsHom (2 * k) (flagTr P ρ l k) :=
  (((IsHom.hom (flagB P ρ l)).mul ((IsHom.curvAlg (canonicalFormFlag P ρ)).pow k)).cast
    (by omega)).trS

theorem shiftY_isHom (k : ℕ) : IsHom (2 * k + 1) (shiftY P ρ k) :=
  (((IsHom.hom (shiftN P ρ)).mul ((IsHom.curvAlg (connN P ρ)).pow k)).cast (by omega)).trS

/-! ### The coefficients -/

/-- The coefficient `λ^{k+1}/k!` of the trace forms. -/
def traceWeight (k : ℕ) : ℂ := evenCoefficient (k + 1) * (((k + 1 : ℕ) : ℝ) : ℂ)

/-- The number of terms in the sums over the degree. -/
def degreeBound : ℕ := finrank ℝ (FlagManifold.E P × WeylBlock.torusModel P) + 1

/-- `C_l = -∑_k λ^{k+1}/k! · tr(B_l F^k)` on `G/T_K`: the form representing
`ch^T(∂_{b_l} χ_ρ)`. -/
def flagC (l : Fin rk) : FormAlg IF (Flag P) ℂ :=
  -∑ k ∈ Finset.range (degreeBound P),
    flagTr P ρ l k * constElt IF (Flag P) (cplxEnd (traceWeight k))

/-- The complex form `-∑_k λ^{k+1}/k! · tr((ρ(κ)⁻¹∇ρ(κ) - ∇) F^k)` on `G/T_K × T_K`. -/
def conjZ : FormAlg IN (Flag P × TK P) ℂ :=
  -∑ k ∈ Finset.range (degreeBound P),
    shiftY P ρ k * constElt IN (Flag P × TK P) (cplxEnd (traceWeight k))

theorem pull_constElt (c : ℂ →L[ℂ] ℂ) :
    pullAlg Prod.fst (fst_smooth P) (constElt IF (Flag P) c) =
      constElt IN (Flag P × TK P) c :=
  (pullAlg_gaugeElt _ _ _).trans (gaugeElt_congr fun _ => rfl)

theorem flagC_term_isHom (l : Fin rk) (k : ℕ) :
    IsHom (2 * k) (flagTr P ρ l k * constElt IF (Flag P) (cplxEnd (traceWeight k))) :=
  ((flagTr_isHom P ρ l k).mul (IsHom.hom (n := 0)
    (SmoothForm.ofFunction (constMap IF (Flag P) (cplxEnd (traceWeight k)))))).cast
      (Nat.add_zero (2 * k))

set_option maxHeartbeats 2000000 in
theorem pull_flagC_mem_center (l : Fin rk) :
    pullAlg Prod.fst (fst_smooth P) (flagC P ρ l) ∈
      Subring.center (FormAlg IN (Flag P × TK P) ℂ) := by
  rw [flagC, map_neg, map_sum]
  refine Subring.neg_mem _ (Subring.sum_mem _ fun k _ => ?_)
  exact IsHom.mem_center (m := k)
    ((flagC_term_isHom P ρ l k).pullAlg Prod.fst (fst_smooth P))

set_option maxHeartbeats 4000000 in
/-- `A = ∑_l p₁^*C_l · p₂^*ϑ^l` at the level of forms. -/
theorem conjZ_eq :
    conjZ P ρ = ∑ l, pullAlg Prod.fst (fst_smooth P) (flagC P ρ l) * XN P l := by
  have hc (l : Fin rk) : pullAlg Prod.fst (fst_smooth P) (flagC P ρ l) * XN P l =
      -∑ k ∈ Finset.range (degreeBound P),
        XN P l * pullAlg Prod.fst (fst_smooth P) (flagTr P ρ l k) *
          constElt IN (Flag P × TK P) (cplxEnd (traceWeight k)) := by
    rw [← (Subring.mem_center_iff.mp (pull_flagC_mem_center P ρ l)) (XN P l), flagC, map_neg,
      map_sum, mul_neg, Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_mul, pull_constElt, mul_assoc]
  rw [conjZ, Finset.sum_congr rfl fun l _ => hc l, Finset.sum_neg_distrib, Finset.sum_comm]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
  rw [shiftY_eq, Finset.sum_mul]

end CartanDetection
