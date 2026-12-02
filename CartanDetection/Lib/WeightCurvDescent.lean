module
public import CartanDetection.Lib.MaurerCartan
public import CartanDetection.Lib.FlagWeights

/-! The curvature `F_μ = d(iμ(pr_𝔱 θ))` of the line bundle of a weight `μ` is pulled back from the
flag manifold `G/T_K`: by the Maurer–Cartan equation `F_μ(v, w) = -iμ(pr_𝔱 [θ v, θ w])`, which is
basic because `pr_𝔱 ∘ Ad(s) = pr_𝔱` for `s ∈ T_K`, `Ad(s)` preserves brackets, and
`pr_𝔱 [u, y] = 0` for `u ∈ Lie(T_K)`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)

/-! ### Brackets with the torus -/

/-- `[Lie(T_K), 𝔤]` lies in the metric complement of `Lie(T_K)`. -/
theorem bracket_torus_normal (u y : P.group.E) (hu : u ∈ torusLie P) :
    groupBracket P.group u y ∈ WeylBlock.normal P := by
  intro t ht
  have h := metric_bracket P t u y
  rw [torusLie_abelian P t u ht hu] at h
  exact h.symm.trans (LinearMap.map_zero₂ P.B y)

theorem prT_bracket_left (u y : P.group.E) (hu : u ∈ torusLie P) :
    prT P (groupBracket P.group u y) = 0 :=
  prT_normal P _ (bracket_torus_normal P u y hu)

theorem prT_bracket_right (u y : P.group.E) (hu : u ∈ torusLie P) :
    prT P (groupBracket P.group y u) = 0 := by
  rw [groupBracket_skew, map_neg, prT_bracket_left P u y hu, neg_zero]

/-- `pr_𝔱 [a₀, a₁]` depends only on the classes of `a₀, a₁` modulo `Lie(T_K)`. -/
theorem prT_bracket_congr (a₀ a₁ c₀ c₁ : P.group.E) (h₀ : a₀ - c₀ ∈ torusLie P)
    (h₁ : a₁ - c₁ ∈ torusLie P) :
    prT P (groupBracket P.group a₀ a₁) = prT P (groupBracket P.group c₀ c₁) := by
  have e₁ : groupBracket P.group a₀ a₁ =
      groupBracket P.group a₀ c₁ + groupBracket P.group a₀ (a₁ - c₁) := by
    change bracketL P a₀ a₁ = bracketL P a₀ c₁ + bracketL P a₀ (a₁ - c₁)
    rw [← map_add, add_sub_cancel]
  have e₂ : groupBracket P.group a₀ c₁ =
      groupBracket P.group c₀ c₁ + groupBracket P.group (a₀ - c₀) c₁ := by
    change bracketL P a₀ c₁ = bracketL P c₀ c₁ + bracketL P (a₀ - c₀) c₁
    rw [← _root_.add_apply, ← map_add, add_sub_cancel]
  rw [e₁, e₂, map_add, map_add, prT_bracket_right P _ _ h₁, prT_bracket_left P _ _ h₀,
    add_zero, add_zero]

/-- `pr_𝔱 [a₀, a₁] = pr_𝔱 [b₀, b₁]` when `aᵢ ≡ Ad(s) bᵢ` modulo `Lie(T_K)`. -/
theorem prT_bracket_adMap (s : TK P) (a₀ a₁ b₀ b₁ : P.group.E)
    (h₀ : a₀ - adMap P s b₀ ∈ torusLie P) (h₁ : a₁ - adMap P s b₁ ∈ torusLie P) :
    prT P (groupBracket P.group a₀ a₁) = prT P (groupBracket P.group b₀ b₁) := by
  rw [prT_bracket_congr P a₀ a₁ _ _ h₀ h₁, adMap_eq, ← adG_bracket, ← adMap_eq, prT_adMap]

theorem weightCoeff_congr (μ : Module.Dual ℝ (torusLie P)) (x y : P.group.E)
    (h : prT P x = prT P y) : weightCoeff P μ x = weightCoeff P μ y := by
  refine ContinuousLinearMap.ext_ring ?_
  rw [weightCoeff_apply, weightCoeff_apply,
    show (⟨prT P x, prT_mem P x⟩ : torusLie P) = ⟨prT P y, prT_mem P y⟩ from Subtype.ext h]

/-! ### The curvature on `G` -/

/-- The curvature `d(iμ(pr_𝔱 θ))` on `G`. -/
def weightCurvG (μ : Module.Dual ℝ (torusLie P)) : SmoothForm IG P.group.G (ℂ →L[ℂ] ℂ) 2 :=
  mextDerivₗ IG 1 (SmoothForm.mapCoeff (weightCoeff P μ) (mcGroup P))

theorem dAlg_weightConn (μ : Module.Dual ℝ (torusLie P)) :
    dAlg (weightConn P μ) = hom 2 (weightCurvG P μ) :=
  dAlg_hom 1 _

/-- `F_μ(v, w) = -iμ(pr_𝔱 [θ v, θ w])`. -/
theorem weightCurvG_apply (μ : Module.Dual ℝ (torusLie P)) (g : P.group.G)
    (v : Fin 2 → TangentSpace IG g) :
    (weightCurvG P μ).1 g v = weightCoeff P μ
      (-groupBracket P.group (toIdentity P g (v 0)) (toIdentity P g (v 1))) := by
  have h : weightCurvG P μ =
      SmoothForm.mapCoeff (weightCoeff P μ) (mextDerivₗ IG 1 (mcGroup P)) :=
    SmoothForm.mextDerivₗ_mapCoeff _ _
  rw [h, mapCoeff_apply']
  exact congrArg (weightCoeff P μ)
    (mextDerivₗ_leftOneForm_apply P.group (ContinuousLinearMap.id ℝ P.group.E) g v)

theorem weightCurvG_isBasic (μ : Module.Dual ℝ (torusLie P)) :
    RoughForm.IsBasic (I := IG) IF (QuotientGroup.mk : P.group.G → Flag P)
      (weightCurvG P μ).1 := by
  refine isBasic_mk P _ fun g s v w hvw => ?_
  rw [weightCurvG_apply, weightCurvG_apply]
  refine weightCoeff_congr P μ _ _ ?_
  rw [map_neg, map_neg, prT_bracket_adMap P s _ _ _ _ (hvw 0) (hvw 1)]

/-! ### Descent to the flag manifold -/

/-- The curvature of the line bundle of the weight `μ` on `G/T_K`. -/
def weightCurvF (μ : Module.Dual ℝ (torusLie P)) :
    SmoothForm (model (FlagManifold.E P)) (Flag P) (ℂ →L[ℂ] ℂ) 2 :=
  SmoothForm.descendedForm (quotient_submersion P) QuotientGroup.mk_surjective
    (weightCurvG P μ) (weightCurvG_isBasic P μ)

theorem mpullback_weightCurvF (μ : Module.Dual ℝ (torusLie P)) :
    SmoothForm.mpullback (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
      (weightCurvF P μ) = weightCurvG P μ :=
  SmoothForm.mpullback_descendedForm

/-- The curvature `d(iμ(pr_𝔱 θ))` on `G` is pulled back from `G/T_K`. -/
theorem pull_weightCurvF (μ : Module.Dual ℝ (torusLie P)) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (hom 2 (weightCurvF P μ)) =
      dAlg (weightConn P μ) :=
  ((pullAlg_hom _ _ 2 _).trans (congrArg (hom 2) (mpullback_weightCurvF P μ))).trans
    (dAlg_weightConn P μ).symm

end CartanDetection
