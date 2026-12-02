module
public import CartanDetection.CharacterClasses
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff

/-! The transgression forms `tr((γ⁻¹dγ)^(2k+1))` are closed.
With `θ = γ⁻¹dγ` one has `dθ = -θ∧θ`, hence `d(θ^m) = -θ^(m+1)` for odd `m`, and the trace of
an even power vanishes by graded cyclicity. Degree transports are absorbed in `Sim`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {F F₁ F₂ F₃ F₁₂ F₂₃ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂]
  [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃]

/-- Two smooth forms agree after transport along an equality of degrees. -/
def Sim {a b : ℕ} (φ : SmoothForm I M F a) (ψ : SmoothForm I M F b) : Prop :=
  ∃ h : a = b, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F q) h φ = ψ

namespace Sim
variable {a b c : ℕ}

theorem refl (φ : SmoothForm I M F a) : Sim φ φ := ⟨rfl, rfl⟩

theorem symm {φ : SmoothForm I M F a} {ψ : SmoothForm I M F b} (h : Sim φ ψ) : Sim ψ φ := by
  obtain ⟨rfl, rfl⟩ := h
  exact refl _

theorem trans {φ : SmoothForm I M F a} {ψ : SmoothForm I M F b} {χ : SmoothForm I M F c}
    (h : Sim φ ψ) (h' : Sim ψ χ) : Sim φ χ := by
  obtain ⟨rfl, rfl⟩ := h
  exact h'

theorem eq {φ ψ : SmoothForm I M F a} (h : Sim φ ψ) : φ = ψ := by
  obtain ⟨h', e⟩ := h
  rw [← e]
  apply Subtype.ext
  funext x
  ext v
  rw [SmoothForm.cast_apply]
  rfl

theorem of_apply {φ : SmoothForm I M F a} {ψ : SmoothForm I M F b} (h : a = b)
    (hv : ∀ x (v : Fin b → TangentSpace I x), ψ.1 x v = φ.1 x (v ∘ Fin.cast h)) : Sim φ ψ := by
  cases h
  exact ⟨rfl, Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => (hv x v).symm)⟩

theorem apply {φ : SmoothForm I M F a} {ψ : SmoothForm I M F b} (h : Sim φ ψ) :
    ∃ h' : a = b, ∀ x (v : Fin b → TangentSpace I x), ψ.1 x v = φ.1 x (v ∘ Fin.cast h') := by
  obtain ⟨h', rfl⟩ := h
  exact ⟨h', fun x v => SmoothForm.cast_apply h' φ x v⟩

theorem cast (h : a = b) (φ : SmoothForm I M F a) :
    Sim φ (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F q) h φ) := ⟨h, rfl⟩

theorem zero (h : a = b) : Sim (0 : SmoothForm I M F a) (0 : SmoothForm I M F b) := by
  cases h
  exact refl _

theorem eq_zero {ψ : SmoothForm I M F b} (h : Sim (0 : SmoothForm I M F a) ψ) : ψ = 0 := by
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem add {φ ψ : SmoothForm I M F a} {φ' ψ' : SmoothForm I M F b} (h : Sim φ φ')
    (h' : Sim ψ ψ') : Sim (φ + ψ) (φ' + ψ') := by
  obtain ⟨rfl, rfl⟩ := h
  rw [← h'.eq]
  exact refl _

theorem smul {φ : SmoothForm I M F a} {ψ : SmoothForm I M F b} (h : Sim φ ψ) (r : ℝ) :
    Sim (r • φ) (r • ψ) := by
  obtain ⟨rfl, rfl⟩ := h
  exact refl _

theorem neg {φ : SmoothForm I M F a} {ψ : SmoothForm I M F b} (h : Sim φ ψ) :
    Sim (-φ) (-ψ) := by
  obtain ⟨rfl, rfl⟩ := h
  exact refl _

theorem mapCoeff {φ : SmoothForm I M F a} {ψ : SmoothForm I M F b} (h : Sim φ ψ)
    (L : F →L[ℝ] F₁) : Sim (SmoothForm.mapCoeff L φ) (SmoothForm.mapCoeff L ψ) := by
  obtain ⟨rfl, rfl⟩ := h
  exact refl _

theorem d {φ : SmoothForm I M F a} {ψ : SmoothForm I M F b} (h : Sim φ ψ) :
    Sim (mextDerivₗ I a φ) (mextDerivₗ I b ψ) := by
  obtain ⟨rfl, rfl⟩ := h
  exact refl _

theorem wedge {a' b' : ℕ} (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {φ : SmoothForm I M F₁ a}
    {φ' : SmoothForm I M F₁ a'} {ψ : SmoothForm I M F₂ b} {ψ' : SmoothForm I M F₂ b'}
    (h : Sim φ φ') (h' : Sim ψ ψ') :
    Sim (SmoothForm.wedgeWith μ φ ψ) (SmoothForm.wedgeWith μ φ' ψ') := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact refl _

end Sim

theorem sim_assoc {k l m : ℕ} (μ₁₂ : F₁ →L[ℝ] F₂ →L[ℝ] F₁₂) (μ₁₂₃ : F₁₂ →L[ℝ] F₃ →L[ℝ] F)
    (μ₂₃ : F₂ →L[ℝ] F₃ →L[ℝ] F₂₃) (μ₁₂₃' : F₁ →L[ℝ] F₂₃ →L[ℝ] F)
    (h : ∀ a b c, μ₁₂₃ (μ₁₂ a b) c = μ₁₂₃' a (μ₂₃ b c))
    (φ : SmoothForm I M F₁ k) (ψ : SmoothForm I M F₂ l) (χ : SmoothForm I M F₃ m) :
    Sim (SmoothForm.wedgeWith μ₁₂₃ (SmoothForm.wedgeWith μ₁₂ φ ψ) χ)
      (SmoothForm.wedgeWith μ₁₂₃' φ (SmoothForm.wedgeWith μ₂₃ ψ χ)) :=
  (Sim.of_apply (Nat.add_assoc k l m).symm fun x v =>
    SmoothForm.wedgeWith_assoc_apply μ₁₂ μ₁₂₃ μ₂₃ μ₁₂₃' h φ ψ χ x v).symm

theorem sim_leibniz {k l n : ℕ} (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ k)
    (ψ : SmoothForm I M F₂ l) {X Y : SmoothForm I M F₃ n}
    (hX : Sim (SmoothForm.wedgeWith μ (mextDerivₗ I k φ) ψ) X)
    (hY : Sim (SmoothForm.wedgeWith μ φ (mextDerivₗ I l ψ)) Y) :
    Sim (mextDerivₗ I (k + l) (SmoothForm.wedgeWith μ φ ψ)) (X + (-1 : ℝ) ^ k • Y) := by
  obtain ⟨hx, rfl⟩ := hX
  obtain ⟨hy, rfl⟩ := hY
  have hn : k + l + 1 = n := by omega
  subst hn
  rw [SmoothForm.mextDerivₗ_wedgeWith]
  exact Sim.refl _

section Gauge
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

local notation "A" => V →L[ℂ] V
local notation "μV" => (mulR (V := V))

@[simp] theorem mulR_apply (a b : A) : μV a b = a * b := rfl

theorem reTrace_apply (c : ℂ) (a : A) :
    reTrace c a = (c * LinearMap.trace ℂ V a.toLinearMap).re := rfl

theorem reTrace_mul_comm (c : ℂ) (a b : A) : reTrace c (a * b) = reTrace c (b * a) := by
  rw [reTrace_apply, reTrace_apply]
  change (c * LinearMap.trace ℂ V (a.toLinearMap * b.toLinearMap)).re =
    (c * LinearMap.trace ℂ V (b.toLinearMap * a.toLinearMap)).re
  rw [LinearMap.trace_mul_comm]

theorem ofFunction_apply' (f : EndMap I M V) (x : M) (v : Fin 0 → TangentSpace I x) :
    (SmoothForm.ofFunction f).1 x v = f x :=
  (DFunLike.congr_fun (congrFun (SmoothForm.coe_ofFunction f) x) v).trans
    (RoughForm.ofFunction_apply (I := I) (f : M → A) x v)

theorem oneForm_apply (x : M) (v : Fin 0 → TangentSpace I x) :
    (oneForm (I := I) (M := M) (V := V)).1 x v = 1 :=
  ofFunction_apply' _ x v

theorem sim_wedge_one {k : ℕ} (φ : SmoothForm I M A k) :
    Sim (SmoothForm.wedgeWith μV φ oneForm) φ :=
  (Sim.of_apply (rfl : k = k + 0) fun x v => by
    rw [SmoothForm.wedgeWith_apply_zero_right, oneForm_apply, mulR_apply, mul_one]
    rfl).symm

theorem sim_one_wedge {k : ℕ} (φ : SmoothForm I M A k) :
    Sim (SmoothForm.wedgeWith μV oneForm φ) φ :=
  (Sim.of_apply (Nat.zero_add k).symm fun x v => by
    rw [SmoothForm.wedgeWith_flip, SmoothForm.wedgeWith_apply_zero_right, oneForm_apply]
    simp only [Nat.zero_mul, pow_zero, one_smul, ContinuousLinearMap.flip_apply, mulR_apply,
      one_mul]).symm

theorem mextDeriv_oneForm : mextDerivₗ I 0 (oneForm (I := I) (M := M) (V := V)) = 0 := by
  let o := oneForm (I := I) (M := M) (V := V)
  have h : Sim (mextDerivₗ I 0 o) (mextDerivₗ I 0 o + (-1 : ℝ) ^ 0 • mextDerivₗ I 0 o) :=
    (sim_wedge_one o).d.symm.trans
      (sim_leibniz μV o o (sim_wedge_one _) (sim_one_wedge _))
  have h' : mextDerivₗ I 0 o = mextDerivₗ I 0 o + mextDerivₗ I 0 o := by
    simpa only [pow_zero, one_smul] using h.eq
  have h'' : mextDerivₗ I 0 o - mextDerivₗ I 0 o = mextDerivₗ I 0 o :=
    sub_eq_of_eq_add h'
  rw [sub_self] at h''
  exact h''.symm

variable (γ γi : EndMap I M V)

theorem sim_ofFunction_mul (f g : EndMap I M V) (h : ∀ x, f x * g x = 1) :
    Sim (SmoothForm.wedgeWith μV (SmoothForm.ofFunction f) (SmoothForm.ofFunction g))
      (oneForm (I := I) (M := M) (V := V)) :=
  Sim.of_apply (rfl : 0 + 0 = 0) fun x v => by
    rw [oneForm_apply, SmoothForm.wedgeWith_apply_zero_right, ofFunction_apply',
      ofFunction_apply', mulR_apply]
    exact (h x).symm

theorem mulR_assoc (a b c : A) : μV (μV a b) c = μV a (μV b c) := mul_assoc a b c

/-- The raw form `γ⁻¹ ∧ dγ`, before identifying its degree `0 + (0 + 1)` with `1`. -/
abbrev rawLog : SmoothForm I M A (0 + (0 + 1)) :=
  SmoothForm.wedgeWith μV (SmoothForm.ofFunction γi) (mextDerivₗ I 0 (SmoothForm.ofFunction γ))

theorem sim_logDerivative : Sim (logDerivative γ γi) (rawLog γ γi) :=
  (Sim.cast _ (rawLog γ γi)).symm

/-- `d(γ⁻¹) = -(γ⁻¹dγ)γ⁻¹`. -/
theorem sim_mextDeriv_inv (h₁ : ∀ x, γi x * γ x = 1) (h₂ : ∀ x, γ x * γi x = 1) :
    Sim (mextDerivₗ I 0 (SmoothForm.ofFunction γi))
      (-SmoothForm.wedgeWith μV (rawLog γ γi) (SmoothForm.ofFunction γi)) := by
  let f := SmoothForm.ofFunction (I := I) γi
  let g := SmoothForm.ofFunction (I := I) γ
  let θ := rawLog γ γi
  let X := SmoothForm.wedgeWith μV (mextDerivₗ I 0 f) g
  let Y := LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M A q)
    (show 0 + (0 + 1) = 0 + 1 + 0 by omega) θ
  -- 0 = d(fg) = df g + f dg
  have hL : Sim (mextDerivₗ I (0 + 0) (SmoothForm.wedgeWith μV f g)) (X + (-1 : ℝ) ^ 0 • Y) :=
    sim_leibniz μV f g (Sim.refl X) (Sim.cast _ θ)
  have h0 : Sim (0 : SmoothForm I M A (0 + 1)) (X + (-1 : ℝ) ^ 0 • Y) := by
    have h := (sim_ofFunction_mul γi γ h₁).d
    rw [mextDeriv_oneForm] at h
    exact h.symm.trans hL
  have he : X = -Y := by
    have h := h0.eq_zero
    rw [pow_zero, one_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  -- df = (df g) f
  have h1 : Sim (SmoothForm.wedgeWith μV X f) (mextDerivₗ I 0 f) :=
    (sim_assoc μV μV μV μV mulR_assoc _ g f).trans
      (((Sim.refl _).wedge μV (sim_ofFunction_mul γ γi h₂)).trans (sim_wedge_one _))
  rw [he, map_neg, LinearMap.neg_apply] at h1
  exact h1.symm.trans (((Sim.cast _ θ).symm.wedge μV (Sim.refl f)).neg)

/-- `dθ = -θ∧θ` for the raw form. -/
theorem sim_mextDeriv_rawLog (h₁ : ∀ x, γi x * γ x = 1) (h₂ : ∀ x, γ x * γi x = 1) :
    Sim (mextDerivₗ I _ (rawLog γ γi))
      (-SmoothForm.wedgeWith μV (rawLog γ γi) (rawLog γ γi)) := by
  let f := SmoothForm.ofFunction (I := I) γi
  let g := SmoothForm.ofFunction (I := I) γ
  let θ := rawLog γ γi
  have hdd : mextDerivₗ I (0 + 1) (mextDerivₗ I 0 g) = 0 :=
    DFunLike.congr_fun (mextDerivₗ_comp_mextDerivₗ I (F := A) 0) g
  have hY : Sim (SmoothForm.wedgeWith μV f (mextDerivₗ I (0 + 1) (mextDerivₗ I 0 g)))
      (0 : SmoothForm I M A (0 + (0 + 1) + (0 + (0 + 1)))) := by
    rw [hdd, map_zero]
    exact Sim.zero (by omega)
  have hX : Sim (SmoothForm.wedgeWith μV (mextDerivₗ I 0 f) (mextDerivₗ I 0 g))
      (-SmoothForm.wedgeWith μV θ θ) := by
    refine ((sim_mextDeriv_inv γ γi h₁ h₂).wedge μV (Sim.refl _)).trans ?_
    rw [map_neg, LinearMap.neg_apply]
    exact (sim_assoc μV μV μV μV mulR_assoc θ f (mextDerivₗ I 0 g)).neg
  have h := sim_leibniz μV f (mextDerivₗ I 0 g) hX hY
  rw [smul_zero, add_zero] at h
  exact h

/-- `dθ = -θ∧θ`. -/
theorem sim_mextDeriv_logDerivative (h₁ : ∀ x, γi x * γ x = 1) (h₂ : ∀ x, γ x * γi x = 1) :
    Sim (mextDerivₗ I 1 (logDerivative γ γi))
      (-SmoothForm.wedgeWith μV (logDerivative γ γi) (logDerivative γ γi)) :=
  (sim_logDerivative γ γi).d.trans ((sim_mextDeriv_rawLog γ γi h₁ h₂).trans
    (((sim_logDerivative γ γi).symm.wedge μV (sim_logDerivative γ γi).symm).neg))

variable {γ γi}

theorem endPow_zero (θ : SmoothForm I M A 1) : endPow θ 0 = oneForm := rfl

theorem endPow_succ (θ : SmoothForm I M A 1) (m : ℕ) :
    endPow θ (m + 1) = SmoothForm.wedgeWith μV (endPow θ m) θ := rfl

/-- `θ` commutes with its powers. -/
theorem sim_comm_endPow (θ : SmoothForm I M A 1) (m : ℕ) :
    Sim (SmoothForm.wedgeWith μV θ (endPow θ m)) (SmoothForm.wedgeWith μV (endPow θ m) θ) := by
  induction m with
  | zero =>
    rw [endPow_zero]
    exact (sim_wedge_one θ).trans (sim_one_wedge θ).symm
  | succ m ih =>
    rw [endPow_succ]
    exact (sim_assoc μV μV μV μV mulR_assoc θ (endPow θ m) θ).symm.trans
      (ih.wedge μV (Sim.refl θ))

/-- `d(θ^m) = -θ^(m+1)` for odd `m` and `0` for even `m`, when `dθ = -θ∧θ`. -/
theorem sim_mextDeriv_endPow (θ : SmoothForm I M A 1)
    (hθ : Sim (mextDerivₗ I 1 θ) (-SmoothForm.wedgeWith μV θ θ)) (m : ℕ) :
    mextDerivₗ I m (endPow θ m) = (if Odd m then (-1 : ℝ) else 0) • endPow θ (m + 1) := by
  induction m with
  | zero =>
    rw [if_neg (by simp), zero_smul, endPow_zero]
    exact mextDeriv_oneForm
  | succ m ih =>
    have hX : Sim (SmoothForm.wedgeWith μV (mextDerivₗ I m (endPow θ m)) θ)
        ((if Odd m then (-1 : ℝ) else 0) • endPow θ (m + 1 + 1)) := by
      rw [ih, map_smul, LinearMap.smul_apply, endPow_succ θ (m + 1)]
      exact Sim.refl _
    have hY : Sim (SmoothForm.wedgeWith μV (endPow θ m) (mextDerivₗ I 1 θ))
        (-endPow θ (m + 1 + 1)) := by
      refine ((Sim.refl _).wedge μV hθ).trans ?_
      rw [map_neg, endPow_succ θ (m + 1), endPow_succ θ m]
      exact (sim_assoc μV μV μV μV mulR_assoc (endPow θ m) θ θ).symm.neg
    have h := (sim_leibniz μV (endPow θ m) θ hX hY).eq
    rw [endPow_succ θ m]
    refine h.trans ?_
    rcases Nat.even_or_odd m with hm | hm
    · rw [if_neg (Nat.not_odd_iff_even.mpr hm), if_pos hm.add_one, hm.neg_one_pow]
      module
    · rw [if_pos hm, if_neg (Nat.not_odd_iff_even.mpr hm.add_one), hm.neg_one_pow]
      module

/-- The trace of an even power of an endomorphism-valued one-form vanishes. -/
theorem mapCoeff_reTrace_endPow (c : ℂ) (θ : SmoothForm I M A 1) {m : ℕ} (hm : Odd m) :
    SmoothForm.mapCoeff (reTrace c) (endPow θ (m + 1)) = 0 := by
  let ν : A →L[ℝ] A →L[ℝ] ℝ := (ContinuousLinearMap.postcomp A (reTrace c)).comp μV
  have hν : ∀ a b, ν a b = ν b a := fun a b => reTrace_mul_comm c a b
  let T := SmoothForm.wedgeWith ν (endPow θ m) θ
  have hT : SmoothForm.mapCoeff (reTrace c) (endPow θ (m + 1)) = T := by
    rw [endPow_succ]
    exact SmoothForm.mapCoeff_wedgeWith_eq_postcomp (reTrace c) μV (endPow θ m) θ
  have hS : Sim (SmoothForm.wedgeWith ν θ (endPow θ m)) T := by
    have := (sim_comm_endPow θ m).mapCoeff (reTrace c)
    rwa [SmoothForm.mapCoeff_wedgeWith_eq_postcomp, SmoothForm.mapCoeff_wedgeWith_eq_postcomp]
      at this
  rw [hT]
  apply Subtype.ext
  funext x
  ext v
  have h1 := SmoothForm.wedgeWith_comm ν hν (endPow θ m) θ x v
  obtain ⟨h', h2⟩ := hS.symm.apply
  rw [h2, Nat.mul_one, hm.neg_one_pow] at h1
  have h3 : T.1 x v = -T.1 x v := by
    refine h1.trans ?_
    rw [neg_one_smul]
    rfl
  change T.1 x v = 0
  linarith

/-- The transgression forms of a gauge transformation are closed. -/
theorem oddChernForm_closed (γ γi : EndMap I M V) (h₁ : ∀ x, γi x * γ x = 1)
    (h₂ : ∀ x, γ x * γi x = 1) (k : ℕ) : oddChernForm γ γi k ∈ closedForms I M (2 * k + 1) := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero, oddChernForm, SmoothForm.mextDerivₗ_mapCoeff,
    sim_mextDeriv_endPow _ (sim_mextDeriv_logDerivative γ γi h₁ h₂), map_smul,
    mapCoeff_reTrace_endPow _ _ (by simp), smul_zero]

end Gauge

theorem closedClass_of_mem {k : ℕ} {φ : SmoothForm I M ℝ k} (h : φ ∈ closedForms I M k) :
    closedClass φ = deRhamCohomology.mk I k ⟨φ, h⟩ := by
  classical
  exact dif_pos h

/-- The transgression forms of a unitary representation are closed, so its odd character is the
sum of their classes. -/
theorem oddCharacter_closed {H : CompactLie} (ρ : UnitaryRep H) (k : ℕ) :
    oddChernForm (I := model H.E) ⟨ρ.act, ρ.smooth⟩
      ⟨fun g => ρ.act g⁻¹, ρ.smooth.comp (contMDiff_inv _ _)⟩ k ∈
        closedForms (model H.E) H.G (2 * k + 1) :=
  oddChernForm_closed _ _
    (fun g => by change ρ.act g⁻¹ * ρ.act g = 1; rw [← map_mul, inv_mul_cancel, map_one])
    (fun g => by change ρ.act g * ρ.act g⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one]) k

end CartanDetection
