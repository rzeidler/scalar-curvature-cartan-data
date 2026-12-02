module
public import CartanDetection.Lib.WeightDecomposition
public import CartanDetection.Lib.DiagonalForms

/-! The trace with values in the ring of scalar forms, homogeneous elements of the form rings,
and compatibilities of pullback with coefficient maps. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection
set_option linter.unusedSectionVars false

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### The scalar valued trace -/

/-- `c ↦ c · 1`, from `ℂ` to `End ℂ`. -/
def cplxEnd : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).restrictScalars ℝ

theorem cplxEnd_apply (c : ℂ) : cplxEnd c 1 = c := by
  change c • (1 : ℂ) = c
  rw [smul_eq_mul, mul_one]

theorem cplxEnd_trC (a : ℂ →L[ℂ] ℂ) : cplxEnd (trC a) = a := by
  refine ContinuousLinearMap.ext_ring ?_
  rw [cplxEnd_apply, trC_scalar]

/-- Complex valued forms as elements of the scalar form ring. -/
def cS : ScalarForms I M →+ FormAlg I M ℂ :=
  DirectSum.toAddMonoid fun k => (DirectSum.of (EndForms I M ℂ) k).comp
    (SmoothForm.mapCoeff (I := I) (M := M) (k := k) cplxEnd).toAddMonoidHom

theorem cS_of (k : ℕ) (φ : SmoothForm I M ℂ k) :
    cS (DirectSum.of (fun k => SmoothForm I M ℂ k) k φ) =
      hom k (SmoothForm.mapCoeff cplxEnd φ) :=
  DirectSum.toAddMonoid_of _ _ _

/-- The trace with values in the scalar form ring. -/
def trS : FormAlg I M V →+ FormAlg I M ℂ := cS.comp trAlg

theorem trS_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    trS (hom k φ) = hom k (SmoothForm.mapCoeff cplxEnd (SmoothForm.mapCoeff trC φ)) := by
  change cS (trAlg (hom k φ)) = _
  rw [trAlg_hom, cS_of]

theorem trS_scal_hom_mul_hom {i j : ℕ} (φ : SmoothForm I M (ℂ →L[ℂ] ℂ) i)
    (ψ : SmoothForm I M (V →L[ℂ] V) j) :
    trS (scal I M V (hom i φ) * hom j ψ) = hom i φ * trS (hom j ψ) := by
  change trS (mapAlg scalarCoeff scalarCoeff_mul scalarCoeff_one (hom i φ) * hom j ψ) = _
  rw [mapAlg_hom, hom_mul_hom, trS_hom, trS_hom, hom_mul_hom]
  congr 1
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', mapCoeff_apply', SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply,
    map_smul, map_smul, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_zsmul, mapCoeff_apply', mapCoeff_apply',
    mapCoeff_apply']
  congr 1
  change cplxEnd (trC (scalarCoeff _ * _)) = _ * cplxEnd (trC _)
  rw [trC_scalarCoeff_mul]
  refine ContinuousLinearMap.ext_ring ?_
  rw [cplxEnd_apply]
  change _ = (φ.1 x _) (cplxEnd (trC _) 1)
  rw [cplxEnd_apply]
  generalize trC (ψ.1 x _) = t
  generalize φ.1 x _ = a
  conv_rhs => rw [show t = t • (1 : ℂ) by simp, map_smul, smul_eq_mul]
  exact mul_comm _ _

theorem trS_scal_mul (s : FormAlg I M ℂ) (a : FormAlg I M V) :
    trS (scal I M V s * a) = s * trS a := by
  induction s using DirectSum.induction_on with
  | zero => rw [map_zero, zero_mul, map_zero, zero_mul]
  | add s s' hs hs' => rw [map_add, add_mul, map_add, hs, hs', add_mul]
  | of i φ =>
    induction a using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add a a' ha ha' => rw [mul_add, map_add, ha, ha', map_add, mul_add]
    | of j ψ => exact trS_scal_hom_mul_hom φ ψ

theorem trS_self_hom (k : ℕ) (φ : SmoothForm I M (ℂ →L[ℂ] ℂ) k) : trS (hom k φ) = hom k φ := by
  rw [trS_hom]
  congr 1
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', mapCoeff_apply', cplxEnd_trC]

/-- On scalar forms the trace is the identity. -/
theorem trS_self (s : FormAlg I M ℂ) : trS s = s := by
  induction s using DirectSum.induction_on with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add, ha, hb]
  | of k φ => exact trS_self_hom k φ

theorem trS_comm (a b : FormAlg I M V) (ha : epsAlg a = a) : trS (a * b) = trS (b * a) :=
  congrArg cS (tr_comm a b ha)

/-! ### Pullbacks -/

section Pull
variable (f : M' → M) (hf : ContMDiff I' I ∞ f)

theorem pullAlg_trS_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    pullAlg f hf (trS (hom k φ)) = trS (pullAlg f hf (hom k φ)) := by
  rw [trS_hom, pullAlg_hom, pullAlg_hom, trS_hom, SmoothForm.mpullback_mapCoeff,
    SmoothForm.mpullback_mapCoeff]

theorem pullAlg_trS (a : FormAlg I M V) : pullAlg f hf (trS a) = trS (pullAlg f hf a) := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | of k φ => exact pullAlg_trS_hom f hf k φ

section MapAlg
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
variable (Φ : (V →L[ℂ] V) →L[ℝ] (V' →L[ℂ] V')) (hmul : ∀ a b, Φ a * Φ b = Φ (a * b))
  (hone : Φ 1 = 1)

theorem pullAlg_mapAlg_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    pullAlg f hf (mapAlg Φ hmul hone (hom k φ)) =
      mapAlg Φ hmul hone (pullAlg f hf (hom k φ)) := by
  rw [mapAlg_hom, pullAlg_hom, pullAlg_hom, mapAlg_hom, SmoothForm.mpullback_mapCoeff]

theorem pullAlg_mapAlg (a : FormAlg I M V) :
    pullAlg f hf (mapAlg Φ hmul hone a) = mapAlg Φ hmul hone (pullAlg f hf a) := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | of k φ => exact pullAlg_mapAlg_hom f hf Φ hmul hone k φ

end MapAlg

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*}
  [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' ∞ M'']
  (g : M'' → M') (hg : ContMDiff I'' I' ∞ g)

theorem pullAlg_pullAlg_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    pullAlg g hg (pullAlg f hf (hom k φ)) = pullAlg (f ∘ g) (hf.comp hg) (hom k φ) := by
  rw [pullAlg_hom, pullAlg_hom, pullAlg_hom, mpullback_mpullback]

theorem pullAlg_pullAlg (a : FormAlg I M V) :
    pullAlg g hg (pullAlg f hf a) = pullAlg (f ∘ g) (hf.comp hg) a := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | of k φ => exact pullAlg_pullAlg_hom f hf g hg k φ

theorem pullAlg_congr_fun {f f' : M' → M} (h : f = f') (hf : ContMDiff I' I ∞ f)
    (hf' : ContMDiff I' I ∞ f') (a : FormAlg I M V) : pullAlg f hf a = pullAlg f' hf' a := by
  subst h
  rfl

end Pull

/-! ### Homogeneous elements -/

/-- Homogeneous elements of degree `n`. -/
def IsHom (n : ℕ) (a : FormAlg I M V) : Prop :=
  ∃ φ : SmoothForm I M (V →L[ℂ] V) n, a = hom n φ

namespace IsHom
variable {n m : ℕ} {a b : FormAlg I M V}

theorem hom (φ : SmoothForm I M (V →L[ℂ] V) n) : IsHom n (hom n φ) := ⟨φ, rfl⟩

theorem cast (h : n = m) (ha : IsHom n a) : IsHom m a := h ▸ ha

theorem mul (ha : IsHom n a) (hb : IsHom m b) : IsHom (n + m) (a * b) := by
  obtain ⟨φ, rfl⟩ := ha
  obtain ⟨ψ, rfl⟩ := hb
  exact ⟨_, hom_mul_hom φ ψ⟩

theorem add (ha : IsHom n a) (hb : IsHom n b) : IsHom n (a + b) := by
  obtain ⟨φ, rfl⟩ := ha
  obtain ⟨ψ, rfl⟩ := hb
  exact ⟨φ + ψ, (hom_add n φ ψ).symm⟩

theorem neg (ha : IsHom n a) : IsHom n (-a) := by
  obtain ⟨φ, rfl⟩ := ha
  exact ⟨-φ, (hom_neg n φ).symm⟩

theorem zero : IsHom n (0 : FormAlg I M V) := ⟨0, (hom_zero n).symm⟩

theorem one : IsHom 0 (1 : FormAlg I M V) := ⟨oneForm, rfl⟩

theorem sum {ι : Type*} (t : Finset ι) (f : ι → FormAlg I M V) (h : ∀ i ∈ t, IsHom n (f i)) :
    IsHom n (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pow (ha : IsHom n a) (k : ℕ) : IsHom (k * n) (a ^ k) := by
  induction k with
  | zero => exact (pow_zero a) ▸ one.cast (Nat.zero_mul n).symm
  | succ k ih => exact (pow_succ a k) ▸ (ih.mul ha).cast (Nat.succ_mul k n).symm

theorem trS (ha : IsHom n a) : IsHom n (trS a) := by
  obtain ⟨φ, rfl⟩ := ha
  exact ⟨_, trS_hom n φ⟩

theorem pullAlg (f : M' → M) (hf : ContMDiff I' I ∞ f) (ha : IsHom n a) :
    IsHom n (pullAlg f hf a) := by
  obtain ⟨φ, rfl⟩ := ha
  exact ⟨_, pullAlg_hom f hf n φ⟩

theorem curvAlg (η : SmoothForm I M (V →L[ℂ] V) 1) : IsHom 2 (curvAlg η) :=
  IsHom.add ⟨_, dAlg_hom 1 η⟩ ((IsHom.hom η).mul (IsHom.hom η))

/-- Even homogeneous scalar forms are central. -/
theorem mem_center {a : FormAlg I M ℂ} (ha : IsHom (2 * m) a) :
    a ∈ Subring.center (FormAlg I M ℂ) := by
  obtain ⟨φ, rfl⟩ := ha
  refine Subring.mem_center_iff.mpr fun g => ?_
  induction g using DirectSum.induction_on with
  | zero => rw [zero_mul, mul_zero]
  | add g g' hg hg' => rw [add_mul, mul_add, hg, hg']
  | of l ψ =>
    exact hom_comm_of_commute (by simp) ψ φ fun x v w => endC_comm _ _

end IsHom

theorem trS_eq_hom_of_isHom {n : ℕ} {a : FormAlg I M V} (ha : IsHom n a) :
    trS a = hom n (SmoothForm.mapCoeff cplxEnd ((trAlg a) n)) := by
  obtain ⟨φ, rfl⟩ := ha
  rw [trS_hom, trAlg_hom]
  exact congrArg (hom n) (congrArg _
    (DirectSum.of_eq_same (β := fun k => SmoothForm I M ℂ k) n _).symm)

/-! ### Scalar forms and functions -/

theorem scal_hom_gaugeElt_comm (k : ℕ) (φ : SmoothForm I M (ℂ →L[ℂ] ℂ) k) (γ : EndMap I M V) :
    scal I M V (hom k φ) * gaugeElt γ = gaugeElt γ * scal I M V (hom k φ) := by
  change mapAlg scalarCoeff scalarCoeff_mul scalarCoeff_one (hom k φ) *
    hom 0 (SmoothForm.ofFunction γ) = hom 0 _ * mapAlg _ _ _ (hom k φ)
  rw [mapAlg_hom]
  exact hom_comm_of_commute (by simp) _ _ fun x v w => by
    rw [mapCoeff_apply', ofFunction_apply', scalarCoeff_apply]
    change _ • (1 : V →L[ℂ] V) * γ x = γ x * _ • (1 : V →L[ℂ] V)
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem scal_gaugeElt_comm (s : FormAlg I M ℂ) (γ : EndMap I M V) :
    scal I M V s * gaugeElt γ = gaugeElt γ * scal I M V s := by
  induction s using DirectSum.induction_on with
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  | of k φ => exact scal_hom_gaugeElt_comm k φ γ

end CartanDetection
