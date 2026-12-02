module
public import CartanDetection.Lib.OddChernClosed
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import CartanDetection.CharacterClasses

/-! Calculus of the odd Chern character of gauge transformations: naturality under pullback,
additivity on block sums, vanishing on the identity, and additivity on products
`ch(γβ) = ch(γ) + ch(β)` through the rotation homotopy
`diag(γ,1) R_t diag(1,β) R_t⁻¹` from `diag(γ,β)` to `diag(γβ,1)`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### Classes of closed forms -/

theorem closedClass_add {k : ℕ} {φ ψ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k)
    (hψ : ψ ∈ closedForms I M k) : closedClass (φ + ψ) = closedClass φ + closedClass ψ := by
  rw [closedClass_of_mem hφ, closedClass_of_mem hψ,
    closedClass_of_mem ((closedForms I M k).add_mem hφ hψ), ← map_add]
  rfl

theorem closedClass_zero {k : ℕ} : closedClass (0 : SmoothForm I M ℝ k) = 0 := by
  rw [closedClass_of_mem (closedForms I M k).zero_mem]
  exact map_zero (deRhamCohomology.mk I k)

section Range
variable [FiniteDimensional ℝ E]

theorem closedClass_eq_zero_of_lt {k : ℕ} (φ : SmoothForm I M ℝ k) (h : finrank ℝ E < k) :
    closedClass φ = 0 := by
  have := subsingleton_deRhamCohomology_of_finrank_lt (I := I) M h
  exact Subsingleton.elim _ _

/-- The sum defining the odd character may be taken over any sufficiently long range. -/
theorem oddChernClass_eq (γ γi : EndMap I M V) (N : ℕ) (hN : finrank ℝ E ≤ N) :
    oddChernClass γ γi = ∑ k ∈ Finset.range (N + 1),
      DirectSum.of _ (2 * k + 1) (closedClass (oddChernForm γ γi k)) := by
  classical
  rw [oddChernClass]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range] at hk
  rw [closedClass_eq_zero_of_lt _ (by omega), map_zero]

end Range

/-! ### Naturality -/

section Naturality
variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
variable (f : M' → M) (hf : ContMDiff I' I ∞ f)

/-- Composition of a gauge transformation with a smooth map. -/
def EndMap.comp (γ : EndMap I M V) : EndMap I' M' V := ⟨γ ∘ f, γ.contMDiff.comp hf⟩

theorem mpullback_cast {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℕ}
    (h : a = b) (φ : SmoothForm I M F a) :
    SmoothForm.mpullback f hf (LinearEquiv.cast (R := ℝ)
      (M := fun q : ℕ ↦ SmoothForm I M F q) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I' M' F q) h
        (SmoothForm.mpullback f hf φ) := by
  cases h
  rfl

theorem mpullback_ofFunction (γ : EndMap I M V) :
    SmoothForm.mpullback f hf (SmoothForm.ofFunction γ) =
      SmoothForm.ofFunction (EndMap.comp f hf γ) := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback]
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mpullback_apply]
  exact (ofFunction_apply' γ (f x) _).trans (ofFunction_apply' (EndMap.comp f hf γ) x v).symm

theorem mpullback_oneForm :
    SmoothForm.mpullback f hf (oneForm (I := I) (M := M) (V := V)) = oneForm :=
  mpullback_ofFunction f hf _

theorem mpullback_logDerivative (γ γi : EndMap I M V) :
    SmoothForm.mpullback f hf (logDerivative γ γi) =
      logDerivative (EndMap.comp f hf γ) (EndMap.comp f hf γi) := by
  rw [logDerivative, mpullback_cast, SmoothForm.mpullback_wedgeWith, mpullback_ofFunction,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_ofFunction]
  rfl

theorem mpullback_endPow (θ : SmoothForm I M (V →L[ℂ] V) 1) (m : ℕ) :
    SmoothForm.mpullback f hf (endPow θ m) = endPow (SmoothForm.mpullback f hf θ) m := by
  induction m with
  | zero => exact mpullback_oneForm f hf
  | succ m ih => rw [endPow_succ, endPow_succ, SmoothForm.mpullback_wedgeWith, ih]

/-- The transgression forms are natural under pullback. -/
theorem mpullback_oddChernForm (γ γi : EndMap I M V) (k : ℕ) :
    SmoothForm.mpullback f hf (oddChernForm γ γi k) =
      oddChernForm (EndMap.comp f hf γ) (EndMap.comp f hf γi) k := by
  rw [oddChernForm, SmoothForm.mpullback_mapCoeff, mpullback_endPow, mpullback_logDerivative]
  rfl

theorem map_closedClass {k : ℕ} {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) :
    deRhamCohomology.map f hf k (closedClass φ) = closedClass (SmoothForm.mpullback f hf φ) := by
  have he := closedForms.coe_mpullback f hf k ⟨φ, hφ⟩
  have h : SmoothForm.mpullback f hf φ ∈ closedForms I' M' k :=
    he ▸ (closedForms.mpullback f hf k ⟨φ, hφ⟩).2
  rw [closedClass_of_mem hφ, closedClass_of_mem h, deRhamCohomology.map_mk]
  exact congrArg _ (Subtype.ext he)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The odd Chern character is natural under pullback. -/
theorem pullback_oddChernClass (γ γi : EndMap I M V) (h₁ : ∀ x, γi x * γ x = 1)
    (h₂ : ∀ x, γ x * γi x = 1) :
    pullback f hf (oddChernClass γ γi) =
      oddChernClass (EndMap.comp f hf γ) (EndMap.comp f hf γi) := by
  classical
  rw [oddChernClass_eq γ γi _ (le_max_left (finrank ℝ E) (finrank ℝ E')),
    oddChernClass_eq _ _ _ (le_max_right (finrank ℝ E) (finrank ℝ E')), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pullback, DirectSum.lmap_of, map_closedClass f hf (oddChernForm_closed γ γi h₁ h₂ k),
    mpullback_oddChernForm]

end Naturality

/-! ### The identity gauge transformation -/

/-- The constant gauge transformation `1`. -/
def constOne : EndMap I M V := ⟨fun _ => 1, contMDiff_const⟩

theorem endPow_zero_form (m : ℕ) :
    endPow (0 : SmoothForm I M (V →L[ℂ] V) 1) (m + 1) = 0 := by
  rw [endPow_succ]
  exact LinearMap.map_zero _

theorem logDerivative_constOne :
    logDerivative (constOne (I := I) (M := M) (V := V)) constOne = 0 := by
  have h0 : rawLog (constOne (I := I) (M := M) (V := V)) constOne = 0 := by
    change SmoothForm.wedgeWith (mulR (V := V)) oneForm (mextDerivₗ I 0 oneForm) = 0
    rw [mextDeriv_oneForm]
    exact LinearMap.map_zero _
  have h := (sim_logDerivative (constOne (I := I) (M := M) (V := V)) constOne).symm
  rw [h0] at h
  exact h.eq_zero

theorem oddChernForm_constOne (k : ℕ) :
    oddChernForm (constOne (I := I) (M := M) (V := V)) constOne k = 0 := by
  rw [oddChernForm, logDerivative_constOne, endPow_zero_form, map_zero]

/-! ### Block sums -/

section Block

local notation "A" => V →L[ℂ] V
local notation "A₂" => (V × V) →L[ℂ] (V × V)

/-- The upper left block. -/
def inl : A →L[ℝ] A₂ := (LinearMap.toContinuousLinearMap
  ({ toFun := fun a => a.prodMap 0
     map_add' := fun a b => ContinuousLinearMap.ext fun x => Prod.ext (by simp) (by simp)
     map_smul' := fun c a => ContinuousLinearMap.ext fun x => Prod.ext (by simp) (by simp) } :
    A →ₗ[ℂ] A₂)).restrictScalars ℝ

/-- The lower right block. -/
def inr : A →L[ℝ] A₂ := (LinearMap.toContinuousLinearMap
  ({ toFun := fun a => (0 : A).prodMap a
     map_add' := fun a b => ContinuousLinearMap.ext fun x => Prod.ext (by simp) (by simp)
     map_smul' := fun c a => ContinuousLinearMap.ext fun x => Prod.ext (by simp) (by simp) } :
    A →ₗ[ℂ] A₂)).restrictScalars ℝ

theorem inl_apply (a : A) (x : V × V) : inl a x = (a x.1, 0) := rfl
theorem inr_apply (a : A) (x : V × V) : inr a x = (0, a x.2) := rfl

theorem inl_mul (a b : A) : inl a * inl b = inl (a * b) :=
  ContinuousLinearMap.ext fun x => Prod.ext rfl rfl

theorem inr_mul (a b : A) : inr a * inr b = inr (a * b) :=
  ContinuousLinearMap.ext fun x => Prod.ext rfl rfl

theorem inl_mul_inr (a b : A) : inl a * inr b = 0 :=
  ContinuousLinearMap.ext fun x => Prod.ext (by simp [inl_apply, inr_apply]) rfl

theorem inr_mul_inl (a b : A) : inr a * inl b = 0 :=
  ContinuousLinearMap.ext fun x => Prod.ext rfl (by simp [inl_apply, inr_apply])

theorem inl_one_add_inr_one : inl (1 : A) + inr (1 : A) = 1 :=
  ContinuousLinearMap.ext fun x => Prod.ext (by simp [inl_apply, inr_apply])
    (by simp [inl_apply, inr_apply])

theorem reTrace_inl (c : ℂ) (a : A) : reTrace c (inl a) = reTrace c a := by
  rw [reTrace_apply, reTrace_apply]
  change (c * LinearMap.trace ℂ (V × V) (LinearMap.prodMap a.toLinearMap 0)).re = _
  rw [LinearMap.trace_prodMap', map_zero, add_zero]

theorem reTrace_inr (c : ℂ) (a : A) : reTrace c (inr a) = reTrace c a := by
  rw [reTrace_apply, reTrace_apply]
  change (c * LinearMap.trace ℂ (V × V) (LinearMap.prodMap 0 a.toLinearMap)).re = _
  rw [LinearMap.trace_prodMap', map_zero, zero_add]

variable {F₁ F₂ F₃ G₁ G₂ G₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
  [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]

theorem mapCoeff_apply' {k : ℕ} (L : F₁ →L[ℝ] G₁) (φ : SmoothForm I M F₁ k) (x : M)
    (v : Fin k → TangentSpace I x) : (SmoothForm.mapCoeff L φ).1 x v = L (φ.1 x v) := by
  rw [SmoothForm.coe_mapCoeff]
  exact RoughForm.mapCoeff_apply L φ.1 x v

/-- Coefficient maps compatible with two pairings pass through the wedge. -/
theorem wedgeWith_mapCoeff_of {k l : ℕ} (μ : G₁ →L[ℝ] G₂ →L[ℝ] G₃) (ν : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (L₁ : F₁ →L[ℝ] G₁) (L₂ : F₂ →L[ℝ] G₂) (L₃ : F₃ →L[ℝ] G₃)
    (h : ∀ a b, μ (L₁ a) (L₂ b) = L₃ (ν a b)) (φ : SmoothForm I M F₁ k)
    (ψ : SmoothForm I M F₂ l) :
    SmoothForm.wedgeWith μ (SmoothForm.mapCoeff L₁ φ) (SmoothForm.mapCoeff L₂ ψ) =
      SmoothForm.mapCoeff L₃ (SmoothForm.wedgeWith ν φ ψ) := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [SmoothForm.wedgeWith_apply, mapCoeff_apply', SmoothForm.wedgeWith_apply, map_smul,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, mapCoeff_apply', mapCoeff_apply', h]

theorem mapCoeff_zero_map {k : ℕ} (φ : SmoothForm I M F₁ k) :
    SmoothForm.mapCoeff (0 : F₁ →L[ℝ] G₁) φ = 0 :=
  Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => by
    rw [mapCoeff_apply']
    rfl)

/-- The block diagonal form with blocks `φ₁` and `φ₂`. -/
def blockForm {k : ℕ} (φ₁ φ₂ : SmoothForm I M A k) : SmoothForm I M A₂ k :=
  SmoothForm.mapCoeff inl φ₁ + SmoothForm.mapCoeff inr φ₂

theorem blockForm_apply {k : ℕ} (φ₁ φ₂ : SmoothForm I M A k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (blockForm φ₁ φ₂).1 x v = inl (φ₁.1 x v) + inr (φ₂.1 x v) := by
  change (SmoothForm.mapCoeff inl φ₁).1 x v + (SmoothForm.mapCoeff inr φ₂).1 x v = _
  rw [mapCoeff_apply', mapCoeff_apply']

theorem block_mul (a b a' b' : A) :
    (inl a + inr b) * (inl a' + inr b') = inl (a * a') + inr (b * b') := by
  rw [add_mul, mul_add, mul_add, inl_mul, inl_mul_inr, inr_mul_inl, inr_mul, add_zero, zero_add]

theorem blockForm_wedge {k l : ℕ} (φ₁ φ₂ : SmoothForm I M A k) (ψ₁ ψ₂ : SmoothForm I M A l) :
    SmoothForm.wedgeWith mulR (blockForm φ₁ φ₂) (blockForm ψ₁ ψ₂) =
      blockForm (SmoothForm.wedgeWith mulR φ₁ ψ₁) (SmoothForm.wedgeWith mulR φ₂ ψ₂) := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [SmoothForm.wedgeWith_apply, blockForm_apply, SmoothForm.wedgeWith_apply,
    SmoothForm.wedgeWith_apply]
  simp only [blockForm_apply, mulR_apply, block_mul, map_smul, map_sum, smul_add,
    Finset.sum_add_distrib, map_zsmul, Units.smul_def]

theorem blockForm_mextDeriv {k : ℕ} (φ₁ φ₂ : SmoothForm I M A k) :
    mextDerivₗ I k (blockForm φ₁ φ₂) = blockForm (mextDerivₗ I k φ₁) (mextDerivₗ I k φ₂) := by
  rw [blockForm, map_add, SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.mextDerivₗ_mapCoeff]
  rfl

theorem blockForm_cast {a b : ℕ} (h : a = b) (φ₁ φ₂ : SmoothForm I M A a) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M A₂ q) h (blockForm φ₁ φ₂) =
      blockForm (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M A q) h φ₁)
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M A q) h φ₂) := by
  cases h
  rfl

/-- The block diagonal gauge transformation. -/
def blockMap (γ β : EndMap I M V) : EndMap I M (V × V) :=
  ⟨fun x => inl (γ x) + inr (β x),
    ((inl (V := V)).contMDiff.comp γ.contMDiff).add ((inr (V := V)).contMDiff.comp β.contMDiff)⟩

theorem blockMap_apply (γ β : EndMap I M V) (x : M) : blockMap γ β x = inl (γ x) + inr (β x) :=
  rfl

theorem ofFunction_blockMap (γ β : EndMap I M V) :
    SmoothForm.ofFunction (blockMap γ β) =
      blockForm (SmoothForm.ofFunction γ) (SmoothForm.ofFunction β) := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [ofFunction_apply', blockForm_apply, ofFunction_apply', ofFunction_apply']
  rfl

theorem oneForm_block :
    (oneForm (I := I) (M := M) (V := V × V)) = blockForm oneForm oneForm := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [oneForm_apply, blockForm_apply, oneForm_apply, inl_one_add_inr_one]

theorem logDerivative_blockMap (γ γi β βi : EndMap I M V) :
    logDerivative (blockMap γ β) (blockMap γi βi) =
      blockForm (logDerivative γ γi) (logDerivative β βi) := by
  rw [logDerivative, logDerivative, logDerivative, ofFunction_blockMap, ofFunction_blockMap,
    blockForm_mextDeriv, blockForm_wedge, blockForm_cast]

theorem endPow_blockForm (θ₁ θ₂ : SmoothForm I M A 1) (m : ℕ) :
    endPow (blockForm θ₁ θ₂) m = blockForm (endPow θ₁ m) (endPow θ₂ m) := by
  induction m with
  | zero => exact oneForm_block
  | succ m ih => rw [endPow_succ, endPow_succ, endPow_succ, ih, blockForm_wedge]

/-- The transgression forms are additive on block sums. -/
theorem oddChernForm_blockMap (γ γi β βi : EndMap I M V) (k : ℕ) :
    oddChernForm (blockMap γ β) (blockMap γi βi) k =
      oddChernForm γ γi k + oddChernForm β βi k := by
  have e1 (c : ℂ) {m : ℕ} (φ : SmoothForm I M A m) :
      SmoothForm.mapCoeff (reTrace c) (SmoothForm.mapCoeff inl φ) =
        SmoothForm.mapCoeff (reTrace c) φ :=
    Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => by
      rw [mapCoeff_apply', mapCoeff_apply', mapCoeff_apply', reTrace_inl])
  have e2 (c : ℂ) {m : ℕ} (φ : SmoothForm I M A m) :
      SmoothForm.mapCoeff (reTrace c) (SmoothForm.mapCoeff inr φ) =
        SmoothForm.mapCoeff (reTrace c) φ :=
    Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => by
      rw [mapCoeff_apply', mapCoeff_apply', mapCoeff_apply', reTrace_inr])
  rw [oddChernForm, logDerivative_blockMap, endPow_blockForm, blockForm, map_add, e1, e2]
  rfl

end Block

/-! ### Products of gauge transformations -/

section Product

local notation "A" => V →L[ℂ] V
local notation "A₂" => (V × V) →L[ℂ] (V × V)

/-- The pointwise product of two gauge transformations. -/
def EndMap.mul (γ β : EndMap I M V) : EndMap I M V :=
  ⟨fun x => γ x * β x, (contDiff_mul (𝕜 := ℝ) (𝔸 := A) (n := ∞)).contMDiff.comp
    (γ.contMDiff.prodMk_space β.contMDiff)⟩

theorem EndMap.mul_apply (γ β : EndMap I M V) (x : M) : EndMap.mul γ β x = γ x * β x := rfl

/-- The transgression forms only depend on the gauge transformation. -/
theorem oddChernForm_congr {γ γ' γi γi' : EndMap I M V} (h : ∀ x, γ x = γ' x)
    (h₂ : ∀ x, γ x * γi x = 1) (h₁' : ∀ x, γi' x * γ' x = 1) (k : ℕ) :
    oddChernForm γ γi k = oddChernForm γ' γi' k := by
  have e : γ = γ' := DFunLike.ext _ _ h
  subst e
  have e' : γi = γi' := DFunLike.ext _ _ fun x => by
    calc γi x = γi' x * γ x * γi x := by rw [h₁' x, one_mul]
      _ = γi' x := by rw [mul_assoc, h₂ x, mul_one]
  rw [e']

/-- The quarter turn `(v, w) ↦ (-w, v)`. -/
def quarterTurn : A₂ := (-(ContinuousLinearMap.snd ℂ V V)).prod (ContinuousLinearMap.fst ℂ V V)

theorem quarterTurn_apply (x : V × V) : quarterTurn x = (-x.2, x.1) := rfl

/-- The rotation `c + s J`. -/
def rot (c s : ℝ) : A₂ := c • (1 : A₂) + s • quarterTurn

theorem rot_apply (c s : ℝ) (x : V × V) : rot c s x = (c • x.1 - s • x.2, c • x.2 + s • x.1) := by
  refine Prod.ext ?_ ?_
  · change c • x.1 + s • (-x.2) = _
    rw [smul_neg, sub_eq_add_neg]
  · rfl

theorem rot_mul_rot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : rot c s * rot c (-s) = (1 : A₂) := by
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_
  · change (rot c s (rot c (-s) x)).1 = x.1
    rw [rot_apply, rot_apply]
    have : (c * c + s * s) • x.1 = x.1 := by rw [← pow_two, ← pow_two, h, one_smul]
    refine Eq.trans ?_ this
    module
  · change (rot c s (rot c (-s) x)).2 = x.2
    rw [rot_apply, rot_apply]
    have : (c * c + s * s) • x.2 = x.2 := by rw [← pow_two, ← pow_two, h, one_smul]
    refine Eq.trans ?_ this
    module

theorem rot_zero : rot 1 0 = (1 : A₂) := by
  rw [rot, one_smul, zero_smul, add_zero]

theorem turn_conj (b : A) : quarterTurn * (inl 1 + inr b) * rot 0 (-1) = inl b + inr 1 := by
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_
  · change (quarterTurn ((inl 1 + inr b : A₂) (rot 0 (-1) x))).1 = _
    rw [rot_apply, quarterTurn_apply]
    simp [inl_apply, inr_apply]
  · change (quarterTurn ((inl 1 + inr b : A₂) (rot 0 (-1) x))).2 = _
    rw [rot_apply, quarterTurn_apply]
    simp [inl_apply, inr_apply]

theorem four_inv {α : Type*} [Monoid α] {a ai R R' b bi : α} (h1 : ai * a = 1)
    (h2 : R' * R = 1) (h3 : bi * b = 1) (h4 : R * R' = 1) :
    (R * bi * R' * ai) * (a * R * b * R') = 1 := by
  calc (R * bi * R' * ai) * (a * R * b * R')
      = R * (bi * (R' * (ai * a) * R) * b) * R' := by simp only [mul_assoc]
    _ = 1 := by rw [h1, mul_one, h2, mul_one, h3, mul_one, h4]

theorem four_inv' {α : Type*} [Monoid α] {a ai R R' b bi : α} (h1 : a * ai = 1)
    (h2 : R' * R = 1) (h3 : b * bi = 1) (h4 : R * R' = 1) :
    (a * R * b * R') * (R * bi * R' * ai) = 1 := by
  calc (a * R * b * R') * (R * bi * R' * ai)
      = a * (R * (b * (R' * R) * bi) * R') * ai := by simp only [mul_assoc]
    _ = 1 := by rw [h2, mul_one, h3, mul_one, h4, mul_one, h1]

section Homotopy
variable (γ γi β βi : EndMap I M V)

local notation "Cyl" => M × Set.Icc (0 : ℝ) 1
local notation "JC" => I.prod (𝓡∂ 1)

/-- The rotation by the angle `±πt/2` at time `t`. -/
def rotMap (sgn : ℝ) : EndMap JC Cyl (V × V) :=
  ⟨fun p => rot (Real.cos (Real.pi / 2 * (p.2 : ℝ))) (sgn * Real.sin (Real.pi / 2 * (p.2 : ℝ))),
    (show ContDiff ℝ ∞ (fun t : ℝ => Real.cos (Real.pi / 2 * t) • (1 : A₂) +
        (sgn * Real.sin (Real.pi / 2 * t)) • quarterTurn) by fun_prop).contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd)⟩

/-- The homotopy `diag(γ,1) R_t diag(1,β) R_t⁻¹`. -/
def homotopy : EndMap JC Cyl (V × V) :=
  EndMap.mul (EndMap.mul (EndMap.mul
    (EndMap.comp Prod.fst contMDiff_fst (blockMap γ constOne)) (rotMap 1))
    (EndMap.comp Prod.fst contMDiff_fst (blockMap constOne β))) (rotMap (-1))

/-- Its pointwise inverse `R_t diag(1,β⁻¹) R_t⁻¹ diag(γ⁻¹,1)`. -/
def homotopyInv : EndMap JC Cyl (V × V) :=
  EndMap.mul (EndMap.mul (EndMap.mul (rotMap 1)
    (EndMap.comp Prod.fst contMDiff_fst (blockMap constOne βi))) (rotMap (-1)))
    (EndMap.comp Prod.fst contMDiff_fst (blockMap γi constOne))

theorem rot_inv (θ : ℝ) : rot (Real.cos θ) (1 * Real.sin θ) *
    rot (Real.cos θ) (-1 * Real.sin θ) = (1 : A₂) := by
  rw [one_mul, neg_one_mul]
  exact rot_mul_rot _ _ (Real.cos_sq_add_sin_sq θ)

theorem rot_inv' (θ : ℝ) : rot (Real.cos θ) (-1 * Real.sin θ) *
    rot (Real.cos θ) (1 * Real.sin θ) = (1 : A₂) := by
  have h := rot_mul_rot (V := V) (Real.cos θ) (-Real.sin θ)
    (by rw [neg_sq]; exact Real.cos_sq_add_sin_sq θ)
  rw [neg_neg] at h
  rw [one_mul, neg_one_mul]
  exact h

theorem block_inv {a ai : A} (h : ai * a = 1) : (inl ai + inr 1) * (inl a + inr 1) = (1 : A₂) := by
  rw [block_mul, h, mul_one, inl_one_add_inr_one]

theorem block_inv' {b bi : A} (h : bi * b = 1) : (inl 1 + inr bi) * (inl 1 + inr b) = (1 : A₂) := by
  rw [block_mul, h, mul_one, inl_one_add_inr_one]

variable {γ γi β βi}

theorem homotopyInv_mul (hγ : ∀ x, γi x * γ x = 1) (hβ : ∀ x, βi x * β x = 1) (p : Cyl) :
    homotopyInv γi βi p * homotopy γ β p = 1 :=
  four_inv (block_inv (hγ p.1)) (rot_inv' _) (block_inv' (hβ p.1)) (rot_inv _)

theorem homotopy_mul (hγ : ∀ x, γ x * γi x = 1) (hβ : ∀ x, β x * βi x = 1) (p : Cyl) :
    homotopy γ β p * homotopyInv γi βi p = 1 :=
  four_inv' (block_inv (hγ p.1)) (rot_inv' _) (block_inv' (hβ p.1)) (rot_inv _)

variable (γ β)

theorem homotopy_zero (x : M) : homotopy γ β (x, 0) = blockMap γ β x := by
  change (inl (γ x) + inr 1) * rot (Real.cos (Real.pi / 2 * (0 : ℝ)))
      (1 * Real.sin (Real.pi / 2 * (0 : ℝ))) * (inl 1 + inr (β x)) *
      rot (Real.cos (Real.pi / 2 * (0 : ℝ))) (-1 * Real.sin (Real.pi / 2 * (0 : ℝ))) =
    inl (γ x) + inr (β x)
  rw [mul_zero, Real.cos_zero, Real.sin_zero, mul_zero, mul_zero, rot_zero, mul_one, mul_one,
    block_mul, mul_one, one_mul]

theorem rot_quarter : rot 0 1 = (quarterTurn : A₂) := by
  rw [rot, zero_smul, zero_add, one_smul]

theorem homotopy_one (x : M) :
    homotopy γ β (x, 1) = blockMap (EndMap.mul γ β) constOne x := by
  change (inl (γ x) + inr 1) * rot (Real.cos (Real.pi / 2 * (1 : ℝ)))
      (1 * Real.sin (Real.pi / 2 * (1 : ℝ))) * (inl 1 + inr (β x)) *
      rot (Real.cos (Real.pi / 2 * (1 : ℝ))) (-1 * Real.sin (Real.pi / 2 * (1 : ℝ))) =
    inl (γ x * β x) + inr 1
  rw [mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_one, rot_quarter,
    mul_assoc, mul_assoc, ← mul_assoc quarterTurn, turn_conj, block_mul, mul_one]

/-- The odd Chern forms of a product are cohomologous to the sum. -/
theorem closedClass_oddChernForm_mul (γ γi β βi : EndMap I M V) (hγ₁ : ∀ x, γi x * γ x = 1)
    (hγ₂ : ∀ x, γ x * γi x = 1) (hβ₁ : ∀ x, βi x * β x = 1) (hβ₂ : ∀ x, β x * βi x = 1)
    (k : ℕ) :
    closedClass (oddChernForm (EndMap.mul γ β) (EndMap.mul βi γi) k) =
      closedClass (oddChernForm γ γi k) + closedClass (oddChernForm β βi k) := by
  have hΩ := oddChernForm_closed (homotopy γ β) (homotopyInv γi βi)
    (homotopyInv_mul hγ₁ hβ₁) (homotopy_mul hγ₂ hβ₂) k
  have hmap := DFunLike.congr_fun
    (deRhamCohomology.map_prodMk_left_zero_eq_map_prodMk_left_one (I := I) (M := M) (2 * k + 1))
    (closedClass (oddChernForm (homotopy γ β) (homotopyInv γi βi) k))
  rw [map_closedClass _ _ hΩ, map_closedClass _ _ hΩ, mpullback_oddChernForm,
    mpullback_oddChernForm] at hmap
  have hprod₁ : ∀ x, EndMap.mul βi γi x * EndMap.mul γ β x = 1 := fun x => by
    change βi x * γi x * (γ x * β x) = 1
    rw [mul_assoc, ← mul_assoc (γi x), hγ₁, one_mul, hβ₁]
  have hprod₂ : ∀ x, EndMap.mul γ β x * EndMap.mul βi γi x = 1 := fun x => by
    change γ x * β x * (βi x * γi x) = 1
    rw [mul_assoc, ← mul_assoc (β x), hβ₂, one_mul, hγ₂]
  have e0 := oddChernForm_congr
    (γ := EndMap.comp (fun x : M => (x, (0 : Set.Icc (0 : ℝ) 1)))
      (contMDiff_id.prodMk contMDiff_const) (homotopy γ β)) (γ' := blockMap γ β)
    (γi := EndMap.comp (fun x : M => (x, (0 : Set.Icc (0 : ℝ) 1)))
      (contMDiff_id.prodMk contMDiff_const) (homotopyInv γi βi))
    (γi' := blockMap γi βi) (homotopy_zero γ β)
    (fun x => homotopy_mul hγ₂ hβ₂ (x, 0))
    (fun x => by rw [blockMap_apply, blockMap_apply, block_mul, hγ₁, hβ₁, inl_one_add_inr_one]) k
  have e1 := oddChernForm_congr
    (γ := EndMap.comp (fun x : M => (x, (1 : Set.Icc (0 : ℝ) 1)))
      (contMDiff_id.prodMk contMDiff_const) (homotopy γ β))
    (γ' := blockMap (EndMap.mul γ β) constOne)
    (γi := EndMap.comp (fun x : M => (x, (1 : Set.Icc (0 : ℝ) 1)))
      (contMDiff_id.prodMk contMDiff_const) (homotopyInv γi βi))
    (γi' := blockMap (EndMap.mul βi γi) constOne) (homotopy_one γ β)
    (fun x => homotopy_mul hγ₂ hβ₂ (x, 1))
    (fun x => by
      rw [blockMap_apply, blockMap_apply, block_mul, hprod₁]
      exact (congrArg (fun t => inl (1 : A) + inr t) (mul_one (1 : A))).trans
        inl_one_add_inr_one) k
  rw [e0, e1, oddChernForm_blockMap, oddChernForm_blockMap, oddChernForm_constOne, add_zero,
    closedClass_add (oddChernForm_closed γ γi hγ₁ hγ₂ k) (oddChernForm_closed β βi hβ₁ hβ₂ k)]
    at hmap
  exact hmap.symm

end Homotopy

variable [FiniteDimensional ℝ E]

/-- Additivity of the odd Chern character on products of gauge transformations. -/
theorem oddChernClass_mul (γ γi β βi : EndMap I M V) (hγ₁ : ∀ x, γi x * γ x = 1)
    (hγ₂ : ∀ x, γ x * γi x = 1) (hβ₁ : ∀ x, βi x * β x = 1) (hβ₂ : ∀ x, β x * βi x = 1) :
    oddChernClass (EndMap.mul γ β) (EndMap.mul βi γi) =
      oddChernClass γ γi + oddChernClass β βi := by
  rw [oddChernClass, oddChernClass, oddChernClass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [closedClass_oddChernForm_mul γ γi β βi hγ₁ hγ₂ hβ₁ hβ₂, map_add]

end Product

/-! ### Primitivity of the odd character of a representation -/

section Primitive
variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [FiniteDimensional ℝ E']

theorem pullback_comp {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L]
    [ChartedSpace H'' L] [IsManifold I'' ∞ L] (f : N → M) (hf : ContMDiff I' I ∞ f)
    (g : L → N) (hg : ContMDiff I'' I' ∞ g) (c : deRhamAlgebra I M) :
    pullback (f ∘ g) (hf.comp hg) c = pullback g hg (pullback f hf c) := by
  classical
  induction c using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of k x =>
    rw [pullback, pullback, pullback, DirectSum.lmap_of, DirectSum.lmap_of, DirectSum.lmap_of,
      deRhamCohomology.map_comp g f hg hf]
    rfl
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- The gauge transformation `ρ ∘ u` for a smooth map `u` into the group. -/
def repMap {H₀ : CompactLie} (ρ : UnitaryRep H₀) (u : N → H₀.G)
    (hu : ContMDiff I' (model H₀.E) ∞ u) : EndMap I' N ρ.V :=
  ⟨fun n => ρ.act (u n), ρ.smooth.comp hu⟩

theorem pullback_oddCharacter {H₀ : CompactLie} (ρ : UnitaryRep H₀) (u : N → H₀.G)
    (hu : ContMDiff I' (model H₀.E) ∞ u) :
    pullback u hu (oddCharacter ρ) =
      oddChernClass (repMap ρ u hu) (repMap ρ (fun n => (u n)⁻¹) hu.inv) :=
  pullback_oddChernClass u hu _ _
    (fun g => by change ρ.act g⁻¹ * ρ.act g = 1; rw [← map_mul, inv_mul_cancel, map_one])
    (fun g => by change ρ.act g * ρ.act g⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one])

/-- The odd character of a representation is primitive: it is additive on pointwise products of
maps into the group. -/
theorem pullback_mul_oddCharacter {H₀ : CompactLie} (ρ : UnitaryRep H₀) (u w : N → H₀.G)
    (hu : ContMDiff I' (model H₀.E) ∞ u) (hw : ContMDiff I' (model H₀.E) ∞ w) :
    pullback (fun n => u n * w n) (hu.mul hw) (oddCharacter ρ) =
      pullback u hu (oddCharacter ρ) + pullback w hw (oddCharacter ρ) := by
  have inv₁ (v : N → H₀.G) (hv : ContMDiff I' (model H₀.E) ∞ v) (n : N) :
      repMap ρ (fun n => (v n)⁻¹) hv.inv n * repMap ρ v hv n = 1 := by
    change ρ.act (v n)⁻¹ * ρ.act (v n) = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  have inv₂ (v : N → H₀.G) (hv : ContMDiff I' (model H₀.E) ∞ v) (n : N) :
      repMap ρ v hv n * repMap ρ (fun n => (v n)⁻¹) hv.inv n = 1 := by
    change ρ.act (v n) * ρ.act (v n)⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [pullback_oddCharacter, pullback_oddCharacter, pullback_oddCharacter,
    ← oddChernClass_mul _ _ _ _ (inv₁ u hu) (inv₂ u hu) (inv₁ w hw) (inv₂ w hw)]
  have e1 : repMap ρ (fun n => u n * w n) (hu.mul hw) =
      EndMap.mul (repMap ρ u hu) (repMap ρ w hw) :=
    DFunLike.ext _ _ fun n => map_mul ρ.act (u n) (w n)
  have e2 : repMap ρ (fun n => (u n * w n)⁻¹) (hu.mul hw).inv =
      EndMap.mul (repMap ρ (fun n => (w n)⁻¹) hw.inv) (repMap ρ (fun n => (u n)⁻¹) hu.inv) :=
    DFunLike.ext _ _ fun n => by
      change ρ.act (u n * w n)⁻¹ = ρ.act (w n)⁻¹ * ρ.act (u n)⁻¹
      rw [mul_inv_rev, map_mul]
  rw [e1, e2]

end Primitive

/-! ### Invariance under multiplicative coefficient maps and equivalent representations -/

section Multiplicative
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
variable (Φ : (V →L[ℂ] V) →L[ℝ] (V' →L[ℂ] V'))

/-- Apply a coefficient map to a gauge transformation. -/
def mapEnd (γ : EndMap I M V) : EndMap I M V' := ⟨fun x => Φ (γ x), Φ.contMDiff.comp γ.contMDiff⟩

theorem ofFunction_mapEnd (γ : EndMap I M V) :
    SmoothForm.ofFunction (mapEnd Φ γ) = SmoothForm.mapCoeff Φ (SmoothForm.ofFunction γ) := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [ofFunction_apply', mapCoeff_apply', ofFunction_apply']
  rfl

theorem mapCoeff_cast {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {a b : ℕ} (h : a = b)
    (φ : SmoothForm I M F a) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M G q) h (SmoothForm.mapCoeff L φ) =
      SmoothForm.mapCoeff L
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F q) h φ) := by
  cases h
  rfl

variable (hmul : ∀ a b, Φ a * Φ b = Φ (a * b)) (hone : Φ 1 = 1)
include hmul

theorem logDerivative_mapEnd (γ γi : EndMap I M V) :
    logDerivative (mapEnd Φ γ) (mapEnd Φ γi) = SmoothForm.mapCoeff Φ (logDerivative γ γi) := by
  rw [logDerivative, logDerivative, ofFunction_mapEnd, ofFunction_mapEnd,
    SmoothForm.mextDerivₗ_mapCoeff,
    wedgeWith_mapCoeff_of (mulR (V := V')) (mulR (V := V)) Φ Φ Φ hmul, mapCoeff_cast]

include hone

theorem endPow_mapCoeff (θ : SmoothForm I M (V →L[ℂ] V) 1) (m : ℕ) :
    endPow (SmoothForm.mapCoeff Φ θ) m = SmoothForm.mapCoeff Φ (endPow θ m) := by
  induction m with
  | zero =>
    apply Subtype.ext
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [endPow_zero, endPow_zero, oneForm_apply, mapCoeff_apply', oneForm_apply, hone]
  | succ m ih =>
    rw [endPow_succ, endPow_succ, ih,
      wedgeWith_mapCoeff_of (mulR (V := V')) (mulR (V := V)) Φ Φ Φ hmul]

/-- A multiplicative, unital, trace-preserving coefficient map does not change the
transgression forms. -/
theorem oddChernForm_mapEnd (htr : ∀ (c : ℂ) a, reTrace c (Φ a) = reTrace c a)
    (γ γi : EndMap I M V) (k : ℕ) :
    oddChernForm (mapEnd Φ γ) (mapEnd Φ γi) k = oddChernForm γ γi k := by
  rw [oddChernForm, logDerivative_mapEnd Φ hmul, endPow_mapCoeff Φ hmul hone, oddChernForm]
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', mapCoeff_apply', mapCoeff_apply', htr]

end Multiplicative

section Conjugation
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']

/-- Conjugation by a linear equivalence, as a real-linear map of endomorphism algebras. -/
def conjEnd (e : V ≃L[ℂ] V') : (V →L[ℂ] V) →L[ℝ] (V' →L[ℂ] V') :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := fun a => (e : V →L[ℂ] V').comp (a.comp (e.symm : V' →L[ℂ] V))
       map_add' := fun a b => by ext x; simp
       map_smul' := fun c a => by ext x; simp } :
      (V →L[ℂ] V) →ₗ[ℂ] (V' →L[ℂ] V'))).restrictScalars ℝ

theorem conjEnd_apply (e : V ≃L[ℂ] V') (a : V →L[ℂ] V) (x : V') :
    conjEnd e a x = e (a (e.symm x)) := rfl

theorem conjEnd_mul (e : V ≃L[ℂ] V') (a b : V →L[ℂ] V) :
    conjEnd e a * conjEnd e b = conjEnd e (a * b) := by
  ext x
  simp [conjEnd_apply]

theorem conjEnd_one (e : V ≃L[ℂ] V') : conjEnd e 1 = 1 := by
  ext x
  simp [conjEnd_apply]

theorem reTrace_conjEnd (e : V ≃L[ℂ] V') (c : ℂ) (a : V →L[ℂ] V) :
    reTrace c (conjEnd e a) = reTrace c a := by
  rw [reTrace_apply, reTrace_apply]
  change (c * LinearMap.trace ℂ V' (e.toLinearEquiv.conj a.toLinearMap)).re = _
  rw [LinearMap.trace_conj']

end Conjugation

end CartanDetection
