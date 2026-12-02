module
public import CartanDetection.Lib.WeightInvariance
public import CartanDetection.Lib.WeightTransgression

/-! Representatives of `κ^* ch^odd(ρ)` on `G/T_K × T_K` built from the trace forms of the
canonical connection. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X) (ρ : UnitaryRep P.group)

/-- The degree `2k+1` representative `-Re(λ^{k+1}/k! · tr(β F^k))` of `κ^* ch^odd(ρ)`. -/
def conjForm (k : ℕ) : SmoothForm (flagTorusModel P) (Flag P × TK P) ℝ (2 * k + 1) :=
  -(SmoothForm.mapCoeff (reMul (evenCoefficient (k + 1)))
    (((k + 1 : ℕ) : ℝ) • shiftTrace P ρ k))

theorem sub_eq_neg_of_add {G : Type*} [AddCommGroup G] {a t d : G} (h : a + t = d) :
    a - d = -t := by
  rw [← h, sub_add_cancel_left]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem conjForm_spec (k : ℕ) :
    conjForm P ρ k ∈ closedForms (flagTorusModel P) (Flag P × TK P) (2 * k + 1) ∧
      closedClass (oddChernForm (gaugeN P ρ) (gaugeNi P ρ) k) = closedClass (conjForm P ρ k) :=
  (oddChernForm_gaugeN_exact P ρ k).elim fun β h => by
    have hodd := oddChernForm_closed _ _ (gaugeNi_mul P ρ) (gaugeN_mul P ρ) k
    have hd := mextDerivₗ_mem_closedForms (flagTorusModel P) (M := Flag P × TK P) (2 * k) β
    have e : oddChernForm (gaugeN P ρ) (gaugeNi P ρ) k -
        mextDerivₗ (flagTorusModel P) (2 * k) β = conjForm P ρ k := sub_eq_neg_of_add h
    have hc : conjForm P ρ k ∈ closedForms (flagTorusModel P) (Flag P × TK P) (2 * k + 1) :=
      e ▸ Submodule.sub_mem _ hodd hd
    exact ⟨hc, closedClass_eq_of_exact hodd hc β
      ((congrArg (fun z => oddChernForm (gaugeN P ρ) (gaugeNi P ρ) k - z) e.symm).trans
        (sub_sub_cancel _ _))⟩

set_option maxHeartbeats 4000000 in
/-- `κ^* ch^odd(ρ)` is the sum of the classes of the forms `conjForm`. -/
theorem pullback_conjFamily_eq_sum :
    pullback (conjFamily P) (conjFamily_smooth P) (oddCharacter ρ) =
      ∑ k ∈ Finset.range (finrank ℝ (FlagManifold.E P × WeylBlock.torusModel P) + 1),
        DirectSum.of _ (2 * k + 1) (closedClass (conjForm P ρ k)) :=
  (pullback_oddCharacter ρ (conjFamily P) (conjFamily_smooth P)).trans
    ((oddChernClass_eq (gaugeN P ρ) (gaugeNi P ρ) _ le_rfl).trans
      (Finset.sum_congr rfl fun k _ => congrArg _ (conjForm_spec P ρ k).2))

end CartanDetection
