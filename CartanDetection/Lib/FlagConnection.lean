module
public import CartanDetection.Lib.TorusProjection
public import CartanDetection.Lib.LeftInvariantLog
public import CartanDetection.Lib.FlagDescent
public import CartanDetection.Lib.TransgressionGauge
public import CartanDetection.Lib.ChernWeil

/-! The canonical connection of the homogeneous bundle `G ×_{T_K} V` over `G/T_K`, written in
the trivialization `[g, v] ↦ ρ(g)v`: the form `-ρ(g) dρ(pr_𝔪 θ) ρ(g)⁻¹` on `G` is basic and
descends to `G/T_K`. In the frame `ρ(g)` it is `d + dρ(pr_𝔱 θ)`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X) (ρ : UnitaryRep P.group)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "A" => ρ.V →L[ℂ] ρ.V

/-- The representation as a gauge transformation on `G`. -/
def repGauge : EndMap IG P.group.G ρ.V := ⟨ρ.act, ρ.smooth⟩

/-- Its inverse. -/
def repGaugeInv : EndMap IG P.group.G ρ.V :=
  ⟨fun g => ρ.act g⁻¹, ρ.smooth.comp (contMDiff_inv _ _)⟩

/-- The left-invariant form `dρ ∘ L ∘ θ` for a linear map `L` of `𝔤`. -/
def leftForm (L : P.group.E →L[ℝ] P.group.E) : SmoothForm IG P.group.G A 1 :=
  ⟨leftInvariantForm P.group
      (ContinuousAlternatingMap.ofSubsingleton ℝ P.group.E A (0 : Fin 1) (repD ρ ∘L L)),
    (leftInvariantForm_smooth _ _).mem_smoothBundleForms⟩

theorem leftForm_apply (L : P.group.E →L[ℝ] P.group.E) (g : P.group.G)
    (v : Fin 1 → TangentSpace IG g) :
    (leftForm P ρ L).1 g v = repD ρ (L (toIdentity P g (v 0))) := rfl

/-- The canonical connection form on `G`: `-ρ(g) dρ(pr_𝔪 θ) ρ(g)⁻¹`. -/
def canonicalFormG : SmoothForm IG P.group.G A 1 :=
  -(LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IG P.group.G A q)
    (show 0 + 1 + 0 = 1 by omega)
    (SmoothForm.wedgeWith (mulR (V := ρ.V))
      (SmoothForm.wedgeWith (mulR (V := ρ.V)) (SmoothForm.ofFunction (repGauge P ρ))
        (leftForm P ρ (prM P)))
      (SmoothForm.ofFunction (repGaugeInv P ρ))) : SmoothForm IG P.group.G A 1)

theorem canonicalFormG_apply (g : P.group.G) (v : Fin 1 → TangentSpace IG g) :
    (canonicalFormG P ρ).1 g v =
      -(ρ.act g * repD ρ (prM P (toIdentity P g (v 0))) * ρ.act g⁻¹) := by
  change -((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IG P.group.G A q)
    (show 0 + 1 + 0 = 1 by omega) _ : SmoothForm IG P.group.G A 1).1 g v) = _
  rw [SmoothForm.cast_apply, SmoothForm.wedgeWith_apply_zero_right, SmoothForm.wedgeWith_flip,
    SmoothForm.wedgeWith_apply_zero_right, ofFunction_apply', ofFunction_apply', leftForm_apply]
  simp only [Nat.zero_mul, pow_zero, one_smul, ContinuousLinearMap.flip_apply, mulR_apply]
  rfl

theorem canonicalFormG_isBasic :
    RoughForm.IsBasic (I := IG) IF (QuotientGroup.mk : P.group.G → Flag P)
      (canonicalFormG P ρ).1 := by
  refine isBasic_mk P _ fun g s v w hvw => ?_
  rw [canonicalFormG_apply, canonicalFormG_apply, prM_eq_adMap_prM P s _ _ (hvw 0), adMap_eq,
    repD_adG, map_mul, mul_inv_rev, map_mul]
  simp only [mul_assoc]

/-- The canonical connection form on `G/T_K`. -/
def canonicalFormFlag : SmoothForm IF (Flag P) A 1 :=
  SmoothForm.descendedForm (quotient_submersion P) QuotientGroup.mk_surjective
    (canonicalFormG P ρ) (canonicalFormG_isBasic P ρ)

theorem mpullback_canonicalFormFlag :
    SmoothForm.mpullback (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
      (canonicalFormFlag P ρ) = canonicalFormG P ρ :=
  SmoothForm.mpullback_descendedForm

/-- `ρ⁻¹dρ = dρ(pr_𝔱 θ) + dρ(pr_𝔪 θ)`. -/
theorem logDerivative_repGauge :
    logDerivative (repGauge P ρ) (repGaugeInv P ρ) =
      leftForm P ρ (prT P) + leftForm P ρ (prM P) := by
  apply Subtype.ext
  funext g
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (logDerivative_hom_apply ρ.act ρ.smooth g v).trans ?_
  change repD ρ (toIdentity P g (v 0)) =
    (leftForm P ρ (prT P)).1 g v + (leftForm P ρ (prM P)).1 g v
  rw [leftForm_apply, leftForm_apply, ← map_add, prM_apply, add_sub_cancel]

theorem repGauge_mul_inv :
    gaugeElt (repGauge P ρ) * gaugeElt (repGaugeInv P ρ) = 1 :=
  gaugeElt_mul _ _ fun g => by
    change ρ.act g * ρ.act g⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]

theorem repGaugeInv_mul :
    gaugeElt (repGaugeInv P ρ) * gaugeElt (repGauge P ρ) = 1 :=
  gaugeElt_mul _ _ fun g => by
    change ρ.act g⁻¹ * ρ.act g = 1
    rw [← map_mul, inv_mul_cancel, map_one]

/-- In the frame `ρ(g)`, the canonical connection is `d + dρ(pr_𝔱 θ)`. -/
theorem conn_canonicalFormG :
    conn (canonicalFormG P ρ) = GradedDifferential.gauge dAlg (gaugeElt (repGaugeInv P ρ))
      (gaugeElt (repGauge P ρ)) (conn (leftForm P ρ (prT P))) := by
  have hd := isGradedDerivation (I := IG) (M := P.group.G) (V := ρ.V)
  have h1 := repGauge_mul_inv P ρ
  have h2 := repGaugeInv_mul P ρ
  have hθ : gaugeElt (repGaugeInv P ρ) * dAlg (gaugeElt (repGauge P ρ)) =
      conn (leftForm P ρ (prT P)) + conn (leftForm P ρ (prM P)) := by
    rw [← conn_add, ← logDerivative_repGauge]
    change hom 0 (SmoothForm.ofFunction (repGaugeInv P ρ)) *
      dAlg (hom 0 (SmoothForm.ofFunction (repGauge P ρ))) = hom 1 (logDerivative _ _)
    rw [logDerivative, hom_cast, dAlg_hom, hom_mul_hom]
  have hA : conn (canonicalFormG P ρ) =
      -(gaugeElt (repGauge P ρ) * conn (leftForm P ρ (prM P)) * gaugeElt (repGaugeInv P ρ)) := by
    change hom 1 (canonicalFormG P ρ) = -(hom 0 (SmoothForm.ofFunction (repGauge P ρ)) *
      hom 1 (leftForm P ρ (prM P)) * hom 0 (SmoothForm.ofFunction (repGaugeInv P ρ)))
    rw [canonicalFormG, hom_neg, hom_cast, hom_mul_hom, hom_mul_hom]
  have hDri : gaugeElt (repGauge P ρ) * dAlg (gaugeElt (repGaugeInv P ρ)) =
      -(dAlg (gaugeElt (repGauge P ρ)) * gaugeElt (repGaugeInv P ρ)) := by
    have h := hd.leibniz (gaugeElt (repGauge P ρ)) (gaugeElt (repGaugeInv P ρ))
    rw [h1, GradedDifferential.D_one hd, eps_gaugeElt] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hDr : dAlg (gaugeElt (repGauge P ρ)) = gaugeElt (repGauge P ρ) *
      (conn (leftForm P ρ (prT P)) + conn (leftForm P ρ (prM P))) := by
    rw [← hθ, ← mul_assoc, h1, one_mul]
  rw [hA, GradedDifferential.gauge, hDri, hDr]
  noncomm_ring

end CartanDetection
