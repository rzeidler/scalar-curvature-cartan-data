module
public import CartanDetection.Lib.DegreeAssembly
public import CartanDetection.Lib.EulerConstant
public import CartanDetection.Lib.PointPresentation

/-! Characteristic classes for the trivial presentation of the point by a compact simply connected
group `H`: the Chern–Weil character of a module of the cover only sees its dimension, and
`ch(Δ_K)` is concentrated in the top degree of the flag manifold. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection
section Generic
variable {E : Type*} {H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I ∞ M]

theorem IsHom.apply_of_ne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {n k : ℕ} {a : FormAlg I M V} (ha : IsHom n a) (hk : k ≠ n) :
    a k = 0 := by
  obtain ⟨φ, rfl⟩ := ha
  exact DirectSum.of_eq_of_ne _ _ _ hk

theorem reCl_apply_of_eq_zero {z : FormAlg I M ℂ} {k : ℕ} (hz : z k = 0) : reCl z k = 0 := by
  unfold reCl
  rw [DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases hn : n = k
  · subst hn
    rw [hz]
    exact congrArg (fun x : deRhamAlgebra I M => x n) (of_closedClass_reC_zero n)
  · exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn)

theorem apply_eq_zero_of_mem_hiDeg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {d k : ℕ} {a : FormAlg I M V}
    (ha : a ∈ hiDeg (I := I) (M := M) (V := V) d) (hk : k < d) : a k = 0 := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, hm, hx⟩ := hx
    exact hx.apply_of_ne (by omega)
  | zero => rfl
  | add x y _ _ hx hy => rw [DirectSum.add_apply, hx, hy, add_zero]
  | neg x _ hx => rw [DFinsupp.neg_apply, hx, neg_zero]

end Generic

namespace PointConstruction

variable (H : CompactLie) [SimplyConnectedSpace H.G]

local notation "P₀" => pointPresentation H
local notation "IF" => model (FlagManifold.E (pointPresentation H))
local notation "IX" => model pointSpace.E
local notation "RF" => FormAlg IF (Flag (pointPresentation H)) ℂ
local notation "dF" => finrank ℝ (FlagManifold.E (pointPresentation H))

set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite (pointPresentation H)).toFinset

attribute [local instance] centerAlgebra

theorem eulerF_mem_hiDeg :
    eulerF (pointPresentation H) ∈
      hiDeg (I := IF) (M := Flag (pointPresentation H)) (V := ℂ) (2 * (Φ).card) :=
  (prod_sub_prod_mem_hiDeg Φ (zcF (pointPresentation H)) (zcF (pointPresentation H))
    (fun α _ => (IsHom.mul (⟨_, rfl⟩ : IsHom 0 (cst IF (Flag (pointPresentation H)) chernScale))
      (weightCurvFHom_isHom (pointPresentation H) α)).mem_hiDeg (by norm_num))
    (fun α _ => by rw [sub_self]; exact zero_mem _)).1

theorem flag_finrank_point : dF = 2 * (Φ).card := by
  have h := flag_finrank_eq (pointPresentation H)
  rw [pointE_finrank, Fintype.card_coe] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem chF_weylElt_eq_eulerF :
    ((chF (pointPresentation H) (weylElt (pointPresentation H)) : Subring.center RF) : RF) =
      eulerF (pointPresentation H) := by
  have hn : dF < 2 * (Φ).card + 1 + 0 := by
    rw [flag_finrank_point H]
    omega
  have h := chF_weylElt_mul_eq (pointPresentation H) hn
    ((IsHom.one (I := IF) (M := Flag (pointPresentation H)) (V := ℂ)).mem_hiDeg le_rfl)
  exact (mul_one _).symm.trans (h.trans (mul_one _))

theorem characterAlt_zero_eq (W : UnitaryRep (spinCover (pointPresentation H)).H) :
    characterAlt (pointPresentation H) W 0 =
      (finrank ℂ W.V : ℝ) • unitAlt (pointPresentation H) := by
  ext v
  simp [characterAlt, curvaturePow, unitAlt, reTrace, evenCoefficient, LinearMap.trace_one]

theorem coverCharacter_point (W : UnitaryRep (spinCover (pointPresentation H)).H) :
    coverCharacter (pointPresentation H) W = DirectSum.of _ 0
      (descClass (pointPresentation H) ((finrank ℂ W.V : ℝ) • unitAlt (pointPresentation H))
        ((unitAlt_descending _).smul _ _)) := by
  rw [coverCharacter, pointSpace_dim, Finset.sum_range_one]
  refine congrArg (DirectSum.of _ 0) ?_
  refine (roughClass_characterForm _ W 0).trans ?_
  refine (closedClass_of_mem (descForm_closed _ _ (characterAlt_descending _ W 0))).symm.trans ?_
  exact descClass_congr _ (characterAlt_zero_eq H W) _ _

/-- On the point, the Chern–Weil character difference of two modules of different dimensions
has nonzero integral. -/
theorem topInt_coverCharacter_sub_ne_zero (W W' : UnitaryRep (spinCover (pointPresentation H)).H)
    (h : finrank ℂ W.V ≠ finrank ℂ W'.V)
    (oX : Manifold.Orientation IX pointSpace.M (Fin (finrank ℝ pointSpace.E))) :
    topInt oX (coverCharacter (pointPresentation H) W - coverCharacter (pointPresentation H) W') ≠
      0 := by
  rw [coverCharacter_point H W, coverCharacter_point H W', ← map_sub, descClass_smul _ _ (unitAlt_descending _),
    descClass_smul _ _ (unitAlt_descending _), ← sub_smul, DirectSum.of_smul,
    LinearMap.map_smul, smul_eq_mul]
  refine mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) ?_
  exact topInt_of_closedClass_ne_zero oX pointE_finrank _
    (descForm_closed _ _ (unitAlt_descending _))
    (descended_ne_zero _ (unitAlt_descending _) (unitAlt_ne_zero' _))

/-- For the point, `ch(Δ_K)` is concentrated in the top degree of the flag manifold. -/
theorem reCl_chF_weylElt_apply_of_ne {k : ℕ} (hk : k ≠ dF) :
    reCl ((chF (pointPresentation H) (weylElt (pointPresentation H)) :
      Subring.center RF) : RF) k = 0 := by
  refine reCl_apply_of_eq_zero ((congrArg (fun z : RF => z k) (chF_weylElt_eq_eulerF H)).trans ?_)
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · exact apply_eq_zero_of_mem_hiDeg (eulerF_mem_hiDeg H) (flag_finrank_point H ▸ h)
  · exact SmoothForm.eq_zero_of_finrank_lt (I := IF) (M := Flag (pointPresentation H)) h _

end PointConstruction
end CartanDetection
