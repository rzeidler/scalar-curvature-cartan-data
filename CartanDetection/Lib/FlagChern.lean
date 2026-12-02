module
public import CartanDetection.Lib.WeightCurvDescent
public import CartanDetection.Lib.ChernHomGen
public import CartanDetection.Lib.ProductFormula
public import CartanDetection.Lib.RealClasses

/-! The Chern character of the weights on the flag manifold `G/T_K`: the forms
`exp(i/2π · F_μ)` descend from `G`, and `e^{iμ} ↦ exp(i/2π · F_μ)` is an algebra homomorphism
`chF` from formal exponential sums to the even forms on `G/T_K` which pulls back to `chHom`.
Elements with real coefficients go to real closed forms. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem conj_chernScale : starRingEnd ℂ chernScale = -chernScale := by
  have h2 : 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [chernScale, map_div₀, Complex.conj_I, h2, Complex.conj_ofReal, neg_div]

theorem conj_evenCoefficient (k : ℕ) :
    starRingEnd ℂ (evenCoefficient k) = (-1) ^ k * evenCoefficient k := by
  rw [evenCoefficient, map_mul, map_pow, conj_chernScale, map_ratCast, neg_pow]
  ring

theorem conjAlg_cst (c : ℂ) : conjAlg (cst I M c) = cst I M (starRingEnd ℂ c) :=
  (conjAlg_constElt _).trans (congrArg (constElt I M) (conjC_cplxEnd c))

theorem dAlg_cst (c : ℂ) : dAlg (cst I M c) = 0 := dAlg_constElt _

theorem dAlg_pow_eq_zero {z : FormAlg I M ℂ} (hz : dAlg z = 0) (k : ℕ) : dAlg (z ^ k) = 0 := by
  induction k with
  | zero => rw [pow_zero]; exact GradedDifferential.D_one (isGradedDerivation (I := I) (M := M) (V := ℂ))
  | succ k ih => rw [pow_succ, isGradedDerivation.leibniz, ih, hz, zero_mul, mul_zero, add_zero]

/-- `(i/2π)^k/k! · z^k` is real and closed for an imaginary closed central `z`. -/
theorem evenCoefficient_mul_pow_mem {z : FormAlg I M ℂ} (hc : conjAlg z = -z) (hd : dAlg z = 0)
    (hcen : z ∈ Subring.center (FormAlg I M ℂ)) (k : ℕ) :
    constElt I M (cplxEnd (evenCoefficient k)) * z ^ k ∈ realClosed (I := I) (M := M) := by
  refine ⟨?_, ?_⟩
  · have hneg : -z = cst I M (-1) * z := by rw [map_neg, map_one, neg_one_mul]
    have hcm : Commute (cst I M (-1)) z := (Subring.mem_center_iff.mp hcen _)
    have h1 : (-1 : ℂ) ^ k * evenCoefficient k * (-1) ^ k = evenCoefficient k := by
      rw [mul_comm ((-1 : ℂ) ^ k), mul_assoc, ← mul_pow]
      norm_num
    rw [map_mul, map_pow, hc, hneg, hcm.mul_pow, ← map_pow, ← cst_apply, conjAlg_cst,
      conj_evenCoefficient, ← mul_assoc, ← map_mul, h1]
  · rw [isGradedDerivation.leibniz, dAlg_constElt, dAlg_pow_eq_zero hd, zero_mul, mul_zero,
      add_zero]

end General

variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "RG" => FormAlg IG P.group.G ℂ
local notation "RF" => FormAlg IF (Flag P) ℂ
local notation "𝔱d" => Module.Dual ℝ (torusLie P)
local notation "AT" => AddMonoidAlgebra ℂ (Module.Dual ℝ (torusLie P))

attribute [local instance] centerAlgebra cenAlgebra

theorem pullMk_injective :
    Function.Injective (pullAlg (V := ℂ) (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) :=
  pullAlg_injective _ _ QuotientGroup.mk_surjective
    ((quotient_submersion P).surjective_mfderiv (by simp))

set_option maxHeartbeats 2000000 in
theorem weightCurvF_add (μ ν : 𝔱d) :
    (hom 2 (weightCurvF P (μ + ν)) : RF) = hom 2 (weightCurvF P μ) + hom 2 (weightCurvF P ν) :=
  pullMk_injective P (((pull_weightCurvF P (μ + ν)).trans
    ((congrArg dAlg (weightConn_add P μ ν)).trans (map_add dAlg _ _))).trans
    ((congrArg₂ (fun a b => a + b) (pull_weightCurvF P μ) (pull_weightCurvF P ν)).symm.trans
      (map_add (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _ _).symm))

/-- `μ ↦ F_μ` on the flag manifold, additively. -/
def weightCurvFHom : 𝔱d →+ RF :=
  AddMonoidHom.mk' (fun μ => hom 2 (weightCurvF P μ)) (weightCurvF_add P)

theorem weightCurvFHom_apply (μ : 𝔱d) : weightCurvFHom P μ = hom 2 (weightCurvF P μ) := rfl

theorem weightCurvFHom_isHom (μ : 𝔱d) : IsHom 2 (weightCurvFHom P μ) := ⟨_, rfl⟩

theorem pull_weightCurvFHom (μ : 𝔱d) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (weightCurvFHom P μ) =
      dAlg (weightConn P μ) := pull_weightCurvF P μ

theorem flag_degreeBound_lt : finrank ℝ (FlagManifold.E P) < degreeBound P * 2 := by
  rw [degreeBound, Module.finrank_prod]
  omega

/-- The Chern character on formal exponential sums, with values in forms on `G/T_K`. -/
def chF : AT →ₐ[ℂ] Subring.center RF :=
  gChHom (weightCurvFHom P) (weightCurvFHom_isHom P) (degreeBound P) (flag_degreeBound_lt P)

/-- `exp(i/2π · F_μ)` on the flag manifold. -/
def chWeightF (μ : 𝔱d) : RF := gCh (weightCurvFHom P) (degreeBound P) μ

theorem chF_single (μ : 𝔱d) (c : ℂ) :
    ((chF P (AddMonoidAlgebra.single μ c) : Subring.center RF) : RF) =
      cst IF (Flag P) c * chWeightF P μ :=
  gChHom_single _ _ _ _ μ c

theorem pull_cst (c : ℂ) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (cst IF (Flag P) c) =
      cst IG P.group.G c :=
  (pullAlg_gaugeElt _ _ _).trans (gaugeElt_congr fun _ => rfl)

set_option maxHeartbeats 2000000 in
theorem pull_chWeightF (μ : 𝔱d) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (chWeightF P μ) =
      chWeight P μ :=
  (map_sum (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _ _).trans
    (Finset.sum_congr rfl fun k _ =>
      (map_mul (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _ _).trans
        (congrArg₂ (fun a b => a * b) (pull_cst P (evenCoefficient k))
          ((map_pow (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _ k).trans
            (congrArg (fun a => a ^ k) (pull_weightCurvFHom P μ)))))

set_option maxHeartbeats 2000000 in
theorem pull_chF_single (μ : 𝔱d) (c : ℂ) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        ((chF P (AddMonoidAlgebra.single μ c) : Subring.center RF) : RF) =
      ((chHom P (AddMonoidAlgebra.single μ c) : Subring.center RG) : RG) :=
  ((congrArg (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P))
    (chF_single P μ c)).trans
    ((map_mul (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _ _).trans
      (congrArg₂ (fun a b => a * b) (pull_cst P c) (pull_chWeightF P μ)))).trans
    (chHom_single P μ c).symm

/-- `chF` followed by pullback to `G`, as an additive map. -/
def pullChF : AT →+ RG :=
  ((pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)).toAddMonoidHom.comp
    (Subring.subtype (Subring.center RF)).toAddMonoidHom).comp (chF P).toRingHom.toAddMonoidHom

/-- `chHom` as an additive map to the form ring. -/
def chHomAdd : AT →+ RG :=
  (Subring.subtype (Subring.center RG)).toAddMonoidHom.comp (chHom P).toRingHom.toAddMonoidHom

set_option maxHeartbeats 2000000 in
/-- `chF` pulls back to `chHom`. -/
theorem pull_chF (a : AT) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        ((chF P a : Subring.center RF) : RF) = ((chHom P a : Subring.center RG) : RG) := by
  change pullChF P a = chHomAdd P a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single μ c => exact pull_chF_single P μ c

/-! ### Reality and closedness -/

theorem conjAlg_pull (a : RF) :
    conjAlg (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) a) =
      pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (conjAlg a) :=
  (pullAlg_mapAlg _ _ conjC conjC_mul conjC_one a).symm

set_option maxHeartbeats 2000000 in
theorem conjAlg_weightCurvF (μ : 𝔱d) :
    conjAlg (weightCurvFHom P μ) = -weightCurvFHom P μ :=
  pullMk_injective P ((conjAlg_pull P _).symm.trans
    (((congrArg conjAlg (pull_weightCurvFHom P μ)).trans
      ((conjAlg_dAlg _).trans ((congrArg dAlg
        (conjAlg_weight _ (conjC_weightCoeff P μ) (mcGroup P))).trans (map_neg dAlg _)))).trans
      ((congrArg Neg.neg (pull_weightCurvFHom P μ)).symm.trans
        (map_neg (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _).symm)))

set_option maxHeartbeats 2000000 in
theorem dAlg_weightCurvF (μ : 𝔱d) : dAlg (weightCurvFHom P μ) = 0 :=
  pullMk_injective P ((pullAlg_dAlg _ _ _).trans
    (((congrArg dAlg (pull_weightCurvFHom P μ)).trans (d_d_hom 1 _)).trans
      (map_zero (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P))).symm))

theorem chWeightF_mem_realClosed (μ : 𝔱d) :
    chWeightF P μ ∈ realClosed (I := IF) (M := Flag P) :=
  Subring.sum_mem _ fun k _ => evenCoefficient_mul_pow_mem (conjAlg_weightCurvF P μ)
    (dAlg_weightCurvF P μ) (gF_mem_center _ (weightCurvFHom_isHom P) μ) k

/-- Formal exponential sums with real coefficients. -/
def realSums : Subring AT :=
  Subring.closure {x | ∃ (μ : 𝔱d) (r : ℝ), x = AddMonoidAlgebra.single μ (r : ℂ)}

theorem single_mem_realSums (μ : 𝔱d) (r : ℝ) :
    AddMonoidAlgebra.single μ (r : ℂ) ∈ realSums P := Subring.subset_closure ⟨μ, r, rfl⟩

theorem cst_real_mem_realClosed (r : ℝ) : cst IF (Flag P) (r : ℂ) ∈ realClosed (I := IF) (M := Flag P) :=
  ⟨(conjAlg_cst _).trans (congrArg (cst IF (Flag P)) (Complex.conj_ofReal r)), dAlg_cst _⟩

/-- The Chern character of a real formal exponential sum is a real closed form. -/
theorem chF_mem_realClosed {a : AT} (ha : a ∈ realSums P) :
    ((chF P a : Subring.center RF) : RF) ∈ realClosed (I := IF) (M := Flag P) := by
  have key : realSums P ≤ ((realClosed (I := IF) (M := Flag P)).comap
      (Subring.subtype (Subring.center RF))).comap (chF P).toRingHom := by
    refine Subring.closure_le.mpr ?_
    rintro x ⟨μ, r, rfl⟩
    change ((chF P (AddMonoidAlgebra.single μ (r : ℂ)) : Subring.center RF) : RF) ∈ realClosed
    rw [chF_single]
    exact Subring.mul_mem _ (cst_real_mem_realClosed P r) (chWeightF_mem_realClosed P μ)
  exact key ha

end CartanDetection
