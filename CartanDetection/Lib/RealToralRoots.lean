module
public import CartanDetection.Lib.CompactRootSpeed
public import Mathlib.LinearAlgebra.RootSystem.BaseChange

/-! The real root space of the ordinary complex roots is canonically the real
dual of the compact torus, using imaginary parts divided by 2π. -/
@[expose] public section
noncomputable section
namespace CartanDetection.ToralCartan
open TauCeti LieAlgebra TensorProduct Submodule Set Module
open scoped TensorProduct
variable {L : Type} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)

/-- Complex-linear forms on the complexified Cartan are determined by their
evaluations on its compact real form. -/
theorem form_zero {f : Dual ℂ (complexSub H)} (h : ∀ x : H, f (torusReal H x) = 0) : f = 0 := by
  ext z
  obtain ⟨hr,hi⟩ := (mem_complexSub H z.val).mp z.prop
  let a : H := ⟨_,hr⟩
  let b : H := ⟨_,hi⟩
  have he : torusReal H a + Complex.I • torusReal H b = z := by
    apply Subtype.ext
    change 1 ⊗ₜ[ℝ] a.val + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] b.val) = z.val
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    exact one_tmul_realPart_add_I_tmul_imaginaryPart L z.val
  rw [← he,map_add,map_smul,h,h]; simp

variable [IsLieAbelian H] [H.IsCartanSubalgebra] [FiniteDimensional ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
local notation "P" => IsKilling.rootSystem (complexSub H)
local notation "R₀" => RootPairing.rootSpan P ℝ

/-- Extend the turns normalization linearly on the real span of roots. -/
def turns : R₀ →ₗ[ℝ] Dual ℝ H where
  toFun a := (2 * Real.pi)⁻¹ • Complex.imLm.comp ((a.val.restrictScalars ℝ).comp (torusReal H))
  map_add' a b := by ext; simp [mul_add]
  map_smul' r a := by ext; simp [mul_left_comm]

variable (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant L)
include hs hp hi

theorem realSpan_imaginary (a : R₀) (x : H) : (a.val (torusReal H x)).re = 0 := by
  obtain ⟨a,ha⟩ := a
  induction ha using Submodule.span_induction with
  | mem f hf => obtain ⟨i,rfl⟩ := hf; exact root_realPart_zero H B hs hp hi i x
  | zero => simp
  | add f g hf hg ih jh => change (f (torusReal H x) + g (torusReal H x)).re = 0; rw [Complex.add_re,ih,jh,add_zero]
  | smul r f hf ih => change (r • f (torusReal H x)).re = 0; simp [ih]

private theorem eval_zero (a : R₀) (x : H) (h : turns H a x = 0) : a.val (torusReal H x) = 0 := by
  apply Complex.ext (realSpan_imaginary H B hs hp hi a x)
  simpa [turns,Real.pi_ne_zero] using h

theorem turns_bijective : Function.Bijective (turns H) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha; apply Subtype.ext; apply form_zero H
    intro x; exact eval_zero H B hs hp hi a x (LinearMap.congr_fun ha x)
  · apply LinearMap.range_eq_top.mp
    have hz : (LinearMap.range (turns H)).dualCoannihilator = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      have hroot (i : (complexSub H).root) : (P).root' i (torusReal H x) = 0 := by
        exact eval_zero H B hs hp hi ⟨_,Submodule.subset_span (Set.mem_range_self i)⟩ x
          (((Submodule.mem_dualCoannihilator x).mp hx) _ (LinearMap.mem_range_self _ _))
      have hall : torusReal H x ∈ ⨅ i, ((P).root' i).ker := by simpa using hroot
      rw [← (P).rootSpan_dualAnnihilator_map_eq_iInf_ker_root',RootPairing.rootSpan,
        RootPairing.IsRootSystem.span_root_eq_top,Submodule.dualAnnihilator_top,Submodule.map_bot] at hall
      have hz' : (torusReal H x).val = 0 := congrArg Subtype.val hall
      apply Subtype.ext; simpa using congrArg (realPart L) hz'
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (turns H)), hz, Submodule.dualAnnihilator_bot]

end CartanDetection.ToralCartan
