module
public import CartanDetection.Lib.ChernWeil
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed

/-! Transgression of Chern–Weil forms along a connection on the cylinder `M × [0,1]`, by the
homotopy operator. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum Set
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### The gauge transform as a form -/

/-- `γ⁻¹ η γ + γ⁻¹ dγ` as a one-form. -/
def gaugeForm (γ γi : EndMap I M V) (η : SmoothForm I M (V →L[ℂ] V) 1) :
    SmoothForm I M (V →L[ℂ] V) 1 :=
  (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M (V →L[ℂ] V) q)
    (show 0 + 1 + 0 = 1 by omega)
    (SmoothForm.wedgeWith (mulR (V := V))
      (SmoothForm.wedgeWith (mulR (V := V)) (SmoothForm.ofFunction γi) η)
      (SmoothForm.ofFunction γ)) : SmoothForm I M (V →L[ℂ] V) 1) + logDerivative γ γi

theorem conn_gaugeForm (γ γi : EndMap I M V) (η : SmoothForm I M (V →L[ℂ] V) 1) :
    conn (gaugeForm γ γi η) = gaugeConn γ γi η := by
  rw [gaugeConn, GradedDifferential.gauge, gaugeForm, logDerivative]
  change hom 1 (_ + _) = hom 0 (SmoothForm.ofFunction γi) * hom 1 η *
    hom 0 (SmoothForm.ofFunction γ) +
      hom 0 (SmoothForm.ofFunction γi) * dAlg (hom 0 (SmoothForm.ofFunction γ))
  rw [hom_add, hom_cast, hom_cast, hom_mul_hom, hom_mul_hom, dAlg_hom, hom_mul_hom]

/-- The Chern–Weil traces of a gauge-transformed connection. -/
theorem chernTotal_gaugeForm (γ γi : EndMap I M V) (h₁ : ∀ x, γi x * γ x = 1)
    (h₂ : ∀ x, γ x * γi x = 1) (η : SmoothForm I M (V →L[ℂ] V) 1) (k : ℕ) :
    chernTotal (gaugeForm γ γi η) k = chernTotal η k := by
  rw [chernTotal, curvAlg, conn_gaugeForm]
  exact trAlg_curv_gaugeConn γ γi h₁ h₂ η k

/-! ### Components of pullbacks -/

section Pull
variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

theorem pullScalar_apply (f : M' → M) (hf : ContMDiff I' I ∞ f) (s : ScalarForms I M) (n : ℕ) :
    (pullScalar f hf s) n = SmoothForm.mpullback f hf (s n) := by
  classical
  induction s using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add a b ha hb => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ha, hb, map_add]
  | of j φ =>
    rw [pullScalar_of]
    by_cases h : j = n
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (fun e => h e.symm),
        DirectSum.of_eq_of_ne _ _ _ (fun e => h e.symm), map_zero]

end Pull

/-! ### Transgression -/

section Cylinder

local notation "Cyl" => M × Icc (0 : ℝ) 1
local notation "JC" => I.prod (𝓡∂ 1)

theorem slice_smooth (c : Icc (0 : ℝ) 1) : ContMDiff I JC ∞ (fun x : M => (x, c)) :=
  contMDiff_id.prodMk contMDiff_const

/-- The transgression of the `k`-th Chern–Weil trace of a connection on the cylinder: the
homotopy operator applied to its component of degree `n + 1`. -/
def transgression (η : SmoothForm JC Cyl (V →L[ℂ] V) 1) (k n : ℕ) : SmoothForm I M ℂ n :=
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (by first | simp | exact le_of_eq rfl)
  ⟨homotopyOperator ((chernTotal η k) (n + 1)).1,
    (IsSmoothForm.homotopyOperator (r := ⊤)
      ((chernTotal η k) (n + 1)).isSmoothForm).mem_smoothBundleForms⟩

theorem coe_transgression (η : SmoothForm JC Cyl (V →L[ℂ] V) 1) (k n : ℕ) :
    (transgression η k n).1 = homotopyOperator ((chernTotal η k) (n + 1)).1 := rfl

/-- The transgression formula: `d` of the transgression is the difference of the Chern–Weil
traces of the two ends. -/
theorem mextDeriv_transgression (η : SmoothForm JC Cyl (V →L[ℂ] V) 1) (k n : ℕ) :
    mextDerivₗ I n (transgression η k n) =
      (chernTotal (SmoothForm.mpullback _ (slice_smooth (I := I) (M := M) 1) η) k) (n + 1) -
        (chernTotal (SmoothForm.mpullback _ (slice_smooth (I := I) (M := M) 0) η) k) (n + 1) := by
  rw [chernTotal_mpullback, chernTotal_mpullback, pullScalar_apply, pullScalar_apply]
  apply Subtype.ext
  funext x
  have hc : mextDeriv ((chernTotal η k) (n + 1)).1 = 0 :=
    (SmoothForm.isClosed_def _).mp ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr
      (mextDeriv_chernTotal η k (n + 1)))
  have key := mextDeriv_homotopyOperator
    (((chernTotal η k) (n + 1)).isSmoothForm.of_le (by simp)) hc x
  rw [mextDerivₗ_apply, coe_transgression]
  simpa only [SmoothForm.coe_mpullback, Submodule.coe_sub, Pi.sub_apply] using key

end Cylinder

end CartanDetection
