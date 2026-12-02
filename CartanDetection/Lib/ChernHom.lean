module
public import CartanDetection.Lib.FlagWeights
public import CartanDetection.Lib.TwistedWeylDegree
public import Mathlib.RingTheory.Nilpotent.Exp

/-! The Chern character of the weights is multiplicative: `ch(μ + ν) = ch(μ) · ch(ν)` for the
forms `ch(μ) = exp(i/2π · F_μ)` on `G`. Hence `e^{iμ} ↦ ch(μ)` extends to a homomorphism from
the group algebra of the weights (formal exponential sums on `Lie(T_K)`) to the even forms on
`G`. -/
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

theorem cplxEnd_one : cplxEnd (1 : ℂ) = 1 := by
  refine ContinuousLinearMap.ext_ring ?_
  rw [cplxEnd_apply]
  rfl

variable (I M) in
/-- Complex constants in the scalar form ring. -/
def cst : ℂ →+* FormAlg I M ℂ where
  toFun c := constElt I M (cplxEnd c)
  map_one' := (congrArg (constElt I M) cplxEnd_one).trans constElt_one
  map_mul' a b := (congrArg (constElt I M) (cplxEnd_mul a b)).symm.trans (constElt_mul _ _).symm
  map_zero' := (congrArg (constElt I M) (map_zero cplxEnd)).trans
    (map_zero (constHom (I := I) (M := M) (V := ℂ)))
  map_add' a b := (congrArg (constElt I M) (map_add cplxEnd a b)).trans
    (map_add (constHom (I := I) (M := M) (V := ℂ)) _ _)

theorem cst_apply (c : ℂ) : cst I M c = constElt I M (cplxEnd c) := rfl

theorem cst_mem_center (c : ℂ) : cst I M c ∈ Subring.center (FormAlg I M ℂ) :=
  constElt_mem_center _

variable (I M) in
/-- The rational scalars act through the constants. -/
@[reducible] def ratModule : Module ℚ (FormAlg I M ℂ) :=
  Module.compHom (FormAlg I M ℂ) ((cst I M).comp (algebraMap ℚ ℂ))

attribute [local instance] ratModule

theorem rat_smul (q : ℚ) (a : FormAlg I M ℂ) : q • a = cst I M (q : ℂ) * a := rfl

theorem exp_eq_cst_sum {z : FormAlg I M ℂ} {N : ℕ} (h : z ^ N = 0) :
    IsNilpotent.exp z =
      ∑ k ∈ Finset.range N, cst I M ((((k.factorial : ℚ)⁻¹ : ℚ) : ℂ)) * z ^ k :=
  (IsNilpotent.exp_eq_sum h).trans (Finset.sum_congr rfl fun _ _ => rfl)

theorem exp_add_of_center {a b : FormAlg I M ℂ} {N N' : ℕ}
    (hb : b ∈ Subring.center (FormAlg I M ℂ)) (ha : a ^ N = 0) (hb' : b ^ N' = 0) :
    IsNilpotent.exp (a + b) = IsNilpotent.exp a * IsNilpotent.exp b :=
  IsNilpotent.exp_add_of_commute (Subring.mem_center_iff.mp hb a) ⟨N, ha⟩ ⟨N', hb'⟩

theorem exp_zero' : IsNilpotent.exp (0 : FormAlg I M ℂ) = 1 := IsNilpotent.exp_zero

theorem IsHom.eq_zero [FiniteDimensional ℝ E] {n : ℕ} {a : FormAlg I M V} (ha : IsHom n a)
    (h : finrank ℝ E < n) : a = 0 := by
  obtain ⟨φ, rfl⟩ := ha
  exact (congrArg (fun ψ : SmoothForm I M (V →L[ℂ] V) n => CartanDetection.hom n ψ)
    (SmoothForm.eq_zero_of_finrank_lt (I := I) (M := M) h φ)).trans
    (hom_zero n)

theorem mapCoeff_add_left {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L L' : F →L[ℝ] F') {k : ℕ}
    (θ : SmoothForm I M F k) :
    SmoothForm.mapCoeff (L + L') θ = SmoothForm.mapCoeff L θ + SmoothForm.mapCoeff L' θ := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply']
  exact (congrArg₂ (fun a b => a + b) (mapCoeff_apply' L θ x v)
    (mapCoeff_apply' L' θ x v)).symm

end General

attribute [local instance] ratModule

variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "RG" => FormAlg IG P.group.G ℂ
local notation "𝔱d" => Module.Dual ℝ (torusLie P)

theorem weightCoeff_add (μ ν : 𝔱d) :
    weightCoeff P (μ + ν) = weightCoeff P μ + weightCoeff P ν := by
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext_ring ?_
  rw [_root_.add_apply, _root_.add_apply, weightCoeff_apply,
    weightCoeff_apply, weightCoeff_apply, LinearMap.add_apply]
  push_cast
  ring

theorem weightConn_add (μ ν : 𝔱d) :
    weightConn P (μ + ν) = weightConn P μ + weightConn P ν :=
  (congrArg (hom 1) ((congrArg (fun L => SmoothForm.mapCoeff L (mcGroup P))
    (weightCoeff_add P μ ν)).trans (mapCoeff_add_left _ _ _))).trans (hom_add 1 _ _)

/-- `i/2π · F_μ`. -/
def zW (μ : 𝔱d) : RG := cst IG P.group.G chernScale * dAlg (weightConn P μ)

theorem dAlg_weightConn_isHom (μ : 𝔱d) : IsHom 2 (dAlg (weightConn P μ)) :=
  ⟨_, dAlg_hom 1 _⟩

theorem dAlg_weightConn_mem_center (μ : 𝔱d) : dAlg (weightConn P μ) ∈ Subring.center RG :=
  IsHom.mem_center (m := 1) (dAlg_weightConn_isHom P μ)

theorem zW_mem_center (μ : 𝔱d) : zW P μ ∈ Subring.center RG :=
  Subring.mul_mem _ (cst_mem_center _) (dAlg_weightConn_mem_center P μ)

theorem zW_add (μ ν : 𝔱d) : zW P (μ + ν) = zW P μ + zW P ν := by
  rw [zW, zW, zW, weightConn_add, map_add, mul_add]

theorem zW_zero : zW P 0 = 0 := by
  have h := zW_add P 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem zW_pow (μ : 𝔱d) (k : ℕ) :
    zW P μ ^ k = cst IG P.group.G (chernScale ^ k) * dAlg (weightConn P μ) ^ k := by
  have hc : Commute (cst IG P.group.G chernScale) (dAlg (weightConn P μ)) :=
    Subring.mem_center_iff.mp (cst_mem_center _) _ |>.symm
  rw [zW, hc.mul_pow, map_pow]

theorem degreeBound_lt : finrank ℝ P.group.E < degreeBound P * 2 := by
  have h := flagTorus_finrank P
  rw [degreeBound, h]
  omega

theorem zW_pow_eq_zero (μ : 𝔱d) : zW P μ ^ degreeBound P = 0 := by
  rw [zW_pow, ((dAlg_weightConn_isHom P μ).pow (degreeBound P)).eq_zero (degreeBound_lt P),
    mul_zero]

/-- `ch(μ) = exp(i/2π · F_μ)`. -/
theorem chWeight_eq_exp (μ : 𝔱d) : chWeight P μ = IsNilpotent.exp (zW P μ) := by
  rw [exp_eq_cst_sum (zW_pow_eq_zero P μ), chWeight]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zW_pow, ← mul_assoc, ← map_mul, ← cst_apply]
  congr 2
  rw [evenCoefficient, mul_comm]

theorem chWeight_add (μ ν : 𝔱d) : chWeight P (μ + ν) = chWeight P μ * chWeight P ν :=
  (chWeight_eq_exp P (μ + ν)).trans ((congrArg IsNilpotent.exp (zW_add P μ ν)).trans
    ((exp_add_of_center (zW_mem_center P ν) (zW_pow_eq_zero P μ) (zW_pow_eq_zero P ν)).trans
      (congrArg₂ (fun a b => a * b) (chWeight_eq_exp P μ).symm (chWeight_eq_exp P ν).symm)))

theorem chWeight_zero : chWeight P 0 = 1 := by
  rw [chWeight_eq_exp, zW_zero]
  exact exp_zero'

theorem chWeight_mem_center (μ : 𝔱d) : chWeight P μ ∈ Subring.center RG := by
  rw [chWeight]
  exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (constElt_mem_center _)
    (Subring.pow_mem _ (dAlg_weightConn_mem_center P μ) k)

/-! ### The homomorphism from the group algebra of the weights -/

/-- Constants as a homomorphism to the centre. -/
def cstC : ℂ →+* Subring.center RG :=
  (cst IG P.group.G).codRestrict (Subring.center RG) fun c => cst_mem_center c

/-- The centre of the scalar form ring of `G` as a complex algebra. -/
@[reducible] def centerAlgebra : Algebra ℂ (Subring.center RG) := (cstC P).toAlgebra

attribute [local instance] centerAlgebra

/-- `μ ↦ ch(μ)` as a monoid homomorphism. -/
def chMonoidHom : Multiplicative 𝔱d →* Subring.center RG where
  toFun μ := ⟨chWeight P μ.toAdd, chWeight_mem_center P _⟩
  map_one' := Subtype.ext (chWeight_zero P)
  map_mul' μ ν := Subtype.ext (chWeight_add P μ.toAdd ν.toAdd)

/-- The Chern character on formal exponential sums: `∑ c_μ e^{iμ} ↦ ∑ c_μ ch(μ)`. -/
def chHom : AddMonoidAlgebra ℂ 𝔱d →ₐ[ℂ] Subring.center RG :=
  AddMonoidAlgebra.lift ℂ (Subring.center RG) 𝔱d (chMonoidHom P)

theorem chHom_single (μ : 𝔱d) (c : ℂ) :
    ((chHom P (AddMonoidAlgebra.single μ c) : Subring.center RG) : RG) =
      cst IG P.group.G c * chWeight P μ := by
  rw [chHom, AddMonoidAlgebra.lift_single]
  rfl

theorem chHom_algebraMap (c : ℂ) :
    ((chHom P (algebraMap ℂ _ c) : Subring.center RG) : RG) = cst IG P.group.G c := by
  rw [AlgHom.commutes]
  rfl

end CartanDetection
