module
public import CartanDetection.Lib.FormAlgebra
public import CartanDetection.Lib.OddChernCalculus

/-! Chern–Weil forms of a connection `d + η` on a trivial bundle: `tr(F^k)` with
`F = dη + η∧η` is closed, gauge invariant and natural under pullback. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The exterior derivative on complex-valued forms of all degrees. -/
def dScalar : ScalarForms I M →+ ScalarForms I M :=
  DirectSum.toAddMonoid fun k => (DirectSum.of (fun k => SmoothForm I M ℂ k) (k + 1)).comp
    (mextDerivₗ I (F := ℂ) k).toAddMonoidHom

theorem dScalar_of (k : ℕ) (φ : SmoothForm I M ℂ k) :
    dScalar (DirectSum.of (fun k => SmoothForm I M ℂ k) k φ) =
      DirectSum.of (fun k => SmoothForm I M ℂ k) (k + 1) (mextDerivₗ I k φ) :=
  DirectSum.toAddMonoid_of _ _ _

theorem dScalar_apply (s : ScalarForms I M) (k : ℕ) :
    (dScalar s) (k + 1) = mextDerivₗ I k (s k) := by
  classical
  induction s using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add a b ha hb => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ha, hb, map_add]
  | of j φ =>
    rw [dScalar_of]
    by_cases h : j = k
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (fun e => h (Nat.succ_injective e).symm),
        DirectSum.of_eq_of_ne _ _ _ (fun e => h e.symm), map_zero]

theorem trAlg_dAlg (a : FormAlg I M V) : trAlg (dAlg a) = dScalar (trAlg a) := by
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | of k φ =>
    exact ((congrArg trAlg (dAlg_hom k φ)).trans (trAlg_hom _ _)).trans
      (((congrArg dScalar (trAlg_hom k φ)).trans (dScalar_of _ _)).trans
        (congrArg _ (SmoothForm.mextDerivₗ_mapCoeff _ _))).symm

/-- The connection form as an element of the total ring. -/
abbrev conn (η : SmoothForm I M (V →L[ℂ] V) 1) : FormAlg I M V := hom 1 η

theorem eps_conn (η : SmoothForm I M (V →L[ℂ] V) 1) : epsAlg (conn η) = -conn η := by
  rw [epsAlg_hom, pow_one, ← hom_neg]
  congr 1
  module

/-- The curvature `dη + η∧η` in the total ring. -/
def curvAlg (η : SmoothForm I M (V →L[ℂ] V) 1) : FormAlg I M V :=
  GradedDifferential.curv dAlg (conn η)

/-- The trace of the `k`-th power of the curvature. -/
def chernTotal (η : SmoothForm I M (V →L[ℂ] V) 1) (k : ℕ) : ScalarForms I M :=
  trAlg (curvAlg η ^ k)

/-- Chern–Weil: the trace of a power of the curvature is closed. -/
theorem dScalar_chernTotal (η : SmoothForm I M (V →L[ℂ] V) 1) (k : ℕ) :
    dScalar (chernTotal η k) = 0 := by
  rw [chernTotal, ← trAlg_dAlg]
  exact GradedDifferential.trace_D_curv_pow isGradedDerivation (eps_conn η) trAlg
    (fun a b ha => tr_comm a b ha) k

/-- Each homogeneous component of the Chern–Weil trace is a closed form. -/
theorem mextDeriv_chernTotal (η : SmoothForm I M (V →L[ℂ] V) 1) (k n : ℕ) :
    mextDerivₗ I n ((chernTotal η k) n) = 0 := by
  rw [← dScalar_apply, dScalar_chernTotal, DirectSum.zero_apply]

/-! ### Gauge transformations -/

/-- A gauge transformation as a degree-zero element of the total ring. -/
abbrev gaugeElt (γ : EndMap I M V) : FormAlg I M V := hom 0 (SmoothForm.ofFunction γ)

theorem eps_gaugeElt (γ : EndMap I M V) : epsAlg (gaugeElt γ) = gaugeElt γ := by
  rw [epsAlg_hom, pow_zero, one_smul]

theorem gaugeElt_mul (γ β : EndMap I M V) (h : ∀ x, γ x * β x = 1) :
    gaugeElt γ * gaugeElt β = 1 := by
  rw [hom_mul_hom, hom_eq_of_sim (sim_ofFunction_mul γ β h)]
  rfl

/-- The gauge transform `γ⁻¹ηγ + γ⁻¹dγ` of a connection form, in the total ring. -/
def gaugeConn (γ γi : EndMap I M V) (η : SmoothForm I M (V →L[ℂ] V) 1) : FormAlg I M V :=
  GradedDifferential.gauge dAlg (gaugeElt γ) (gaugeElt γi) (conn η)

/-- The Chern–Weil traces are gauge invariant. -/
theorem trAlg_curv_gaugeConn (γ γi : EndMap I M V) (h₁ : ∀ x, γi x * γ x = 1)
    (h₂ : ∀ x, γ x * γi x = 1) (η : SmoothForm I M (V →L[ℂ] V) 1) (k : ℕ) :
    trAlg (GradedDifferential.curv dAlg (gaugeConn γ γi η) ^ k) = chernTotal η k :=
  GradedDifferential.trace_curv_gauge_pow isGradedDerivation (eps_conn η) (eps_gaugeElt γ)
    (eps_gaugeElt γi) (gaugeElt_mul γi γ h₁) (gaugeElt_mul γ γi h₂) trAlg
    (fun a b ha => tr_comm a b ha) k

/-! ### Naturality -/

section Naturality
variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
variable (f : M' → M) (hf : ContMDiff I' I ∞ f)

theorem pull_mul_aux {i j : ℕ} (a : SmoothForm I M (V →L[ℂ] V) i)
    (b : SmoothForm I M (V →L[ℂ] V) j) :
    hom (i + j) (SmoothForm.mpullback f hf (SmoothForm.wedgeWith (mulR (V := V)) a b)) =
      hom i (SmoothForm.mpullback f hf a) * hom j (SmoothForm.mpullback f hf b) := by
  rw [hom_mul_hom, SmoothForm.mpullback_wedgeWith]

/-- Pullback as a ring homomorphism of total rings. -/
def pullAlg : FormAlg I M V →+* FormAlg I' M' V :=
  DirectSum.toSemiring
    (fun k => (DirectSum.of (EndForms I' M' V) k).comp
      (SmoothForm.mpullback (F := V →L[ℂ] V) (k := k) f hf).toAddMonoidHom)
    (congrArg (hom 0) (mpullback_oneForm f hf))
    (fun a b => pull_mul_aux f hf a b)

theorem pullAlg_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    pullAlg f hf (hom k φ) = hom k (SmoothForm.mpullback f hf φ) :=
  DirectSum.toSemiring_of _ _ _ _ _

theorem pullAlg_dAlg (a : FormAlg I M V) : pullAlg f hf (dAlg a) = dAlg (pullAlg f hf a) := by
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | of k φ =>
    exact ((congrArg (pullAlg f hf) (dAlg_hom k φ)).trans (pullAlg_hom f hf _ _)).trans
      (((congrArg dAlg (pullAlg_hom f hf k φ)).trans (dAlg_hom _ _)).trans
        (congrArg _ (SmoothForm.mextDerivₗ_mpullback f hf k φ))).symm

/-- Pullback of complex-valued forms of all degrees. -/
def pullScalar : ScalarForms I M →+ ScalarForms I' M' :=
  DirectSum.toAddMonoid fun k => (DirectSum.of (fun k => SmoothForm I' M' ℂ k) k).comp
    (SmoothForm.mpullback (F := ℂ) (k := k) f hf).toAddMonoidHom

theorem pullScalar_of (k : ℕ) (φ : SmoothForm I M ℂ k) :
    pullScalar f hf (DirectSum.of (fun k => SmoothForm I M ℂ k) k φ) =
      DirectSum.of (fun k => SmoothForm I' M' ℂ k) k (SmoothForm.mpullback f hf φ) :=
  DirectSum.toAddMonoid_of _ _ _

theorem trAlg_pullAlg (a : FormAlg I M V) :
    trAlg (pullAlg f hf a) = pullScalar f hf (trAlg a) := by
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | of k φ =>
    exact ((congrArg trAlg (pullAlg_hom f hf k φ)).trans (trAlg_hom _ _)).trans
      (((congrArg (pullScalar f hf) (trAlg_hom k φ)).trans (pullScalar_of f hf _ _)).trans
        (congrArg _ (SmoothForm.mpullback_mapCoeff _ f hf φ))).symm

/-- The Chern–Weil traces are natural under pullback. -/
theorem chernTotal_mpullback (η : SmoothForm I M (V →L[ℂ] V) 1) (k : ℕ) :
    chernTotal (SmoothForm.mpullback f hf η) k = pullScalar f hf (chernTotal η k) := by
  have hc : curvAlg (SmoothForm.mpullback f hf η) = pullAlg f hf (curvAlg η) := by
    rw [curvAlg, curvAlg, GradedDifferential.curv, GradedDifferential.curv,
      (pullAlg f hf).map_add, (pullAlg f hf).map_mul, pullAlg_dAlg, pullAlg_hom]
  rw [chernTotal, chernTotal, hc, ← (pullAlg f hf).map_pow, trAlg_pullAlg]

end Naturality

end CartanDetection
