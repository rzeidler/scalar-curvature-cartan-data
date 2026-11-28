module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! The Beta integral `∫₀¹ x^k (1-x)^k dx = (k!)²/(2k+1)!`, in real polynomial form. -/
@[expose] public section
noncomputable section
open scoped Nat
namespace CartanDetection

theorem prod_range_add (k : ℕ) :
    (k ! : ℂ) * ∏ j ∈ Finset.range (k + 1), ((k + 1 : ℂ) + j) = ((2 * k + 1)! : ℕ) := by
  have h := Nat.factorial_mul_ascFactorial k (k + 1)
  rw [Nat.ascFactorial_eq_prod_range] at h
  have h2 : (2 * k + 1) = k + (k + 1) := by ring
  rw [h2, ← h]
  push_cast
  rfl

theorem integral_pow_mul_one_sub_pow (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ k = ((k ! : ℝ)) ^ 2 / ((2 * k + 1)! : ℕ) := by
  have hb := Complex.betaIntegral_eval_nat_add_one_right (u := (k + 1 : ℂ))
    (by
      have : ((k : ℂ) + 1).re = k + 1 := by simp
      rw [this]
      positivity) k
  have hint : Complex.betaIntegral (k + 1) (k + 1) =
      ((∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ k : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [add_sub_cancel_right, Complex.cpow_natCast]
    push_cast
    rfl
  rw [hint] at hb
  have hne : (∏ j ∈ Finset.range (k + 1), ((k + 1 : ℂ) + j)) ≠ 0 := by
    intro h0
    have := prod_range_add k
    rw [h0, mul_zero] at this
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) this.symm
  have hval : ((∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ k : ℝ) : ℂ) =
      (((k ! : ℝ)) ^ 2 / ((2 * k + 1)! : ℕ) : ℝ) := by
    rw [hb]
    push_cast
    rw [← prod_range_add k]
    have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  exact Complex.ofReal_injective hval

end CartanDetection
