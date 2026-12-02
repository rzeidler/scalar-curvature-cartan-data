module
public import CartanDetection.Lib.InvariantForms
public import CartanDetection.Lib.OddChernClosed
public import CartanDetection.Lib.SpinTransport

/-! The Chern–Weil alternating maps `characterAlt` are horizontal, invariant under the isotropy
group and under `dσ`. Hence the Chern–Weil forms on `X` are smooth and closed. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module
open scoped Manifold ContDiff
namespace CartanDetection

section Wedge
variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- A paired wedge of equivariant alternating maps is equivariant. -/
theorem pairedWedge_equivariant {k l : ℕ} (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y))
    (φ : E [⋀^Fin k]→L[ℝ] F₁) (ψ : E [⋀^Fin l]→L[ℝ] F₂) (T : E → E) (R₁ : F₁ → F₁)
    (R₂ : F₂ → F₂) (R₃ : F₃ →L[ℝ] F₃) (hφ : ∀ a, φ (fun i => T (a i)) = R₁ (φ a))
    (hψ : ∀ a, ψ (fun i => T (a i)) = R₂ (ψ a))
    (hR : ∀ a b, μ (R₁ (φ a)) (R₂ (ψ b)) = R₃ (μ (φ a) (ψ b))) (a : Fin (k + l) → E) :
    ContinuousAlternatingMap.pairedWedge μ hμ φ ψ (fun i => T (a i)) =
      R₃ (ContinuousAlternatingMap.pairedWedge μ hμ φ ψ a) := by
  rw [ContinuousAlternatingMap.pairedWedge_apply, ContinuousAlternatingMap.pairedWedge_apply,
    map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul,
    hφ (fun i => a (σ (Fin.castAdd l i))), hψ (fun j => a (σ (Fin.natAdd k j))), hR]

end Wedge

variable {X : SymmetricSpace} (P : Presentation X)

theorem tangentProjection_apply (x : P.group.E) :
    tangentProjection P x = (2 : ℝ)⁻¹ • (x - dsigma P x) := rfl

theorem tangentProjection_fixed (x : P.group.E) (hx : x ∈ sigmaEigenspace P 1) :
    tangentProjection P x = 0 := by
  rw [tangentProjection_apply, (mem_sigmaEigenspace_one P x).mp hx, sub_self, smul_zero]

theorem tangentProjection_mem (x : P.group.E) : tangentProjection P x ∈ sigmaEigenspace P (-1) := by
  rw [mem_sigmaEigenspace_neg, tangentProjection_apply, map_smul, map_sub, dsigma_dsigma,
    ← smul_neg, neg_sub]

theorem tangentProjection_idem (x : P.group.E) :
    tangentProjection P (tangentProjection P x) = tangentProjection P x := by
  have h := (mem_sigmaEigenspace_neg P _).mp (tangentProjection_mem P x)
  rw [tangentProjection_apply (P := P) (tangentProjection P x), h]
  module

theorem tangentProjection_dsigma (x : P.group.E) :
    tangentProjection P (dsigma P x) = -tangentProjection P x := by
  rw [tangentProjection_apply, tangentProjection_apply, dsigma_dsigma]
  module

variable (W : UnitaryRep (spinCover P).H)

local notation "EndW" => W.V →L[ℂ] W.V

theorem curvature_equivariant (T : P.group.E → P.group.E) (R : P.group.E → P.group.E)
    (C : EndW →L[ℝ] EndW) (hT : ∀ x, tangentProjection P (T x) = R (tangentProjection P x))
    (hR : ∀ x y, curvaturePairing P W (R (tangentProjection P x)) (R (tangentProjection P y)) =
      C (curvaturePairing P W (tangentProjection P x) (tangentProjection P y)))
    (a : Fin (1 + 1) → P.group.E) :
    curvature P W (fun i => T (a i)) = C (curvature P W a) :=
  pairedWedge_equivariant _ _ _ _ T R R C
    (fun a => by simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, hT])
    (fun a => by simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, hT])
    (fun a b => by simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, hR]) a

theorem curvaturePow_equivariant (T : P.group.E → P.group.E) (C : EndW →L[ℝ] EndW)
    (hc : ∀ a, curvature P W (fun i => T (a i)) = C (curvature P W a)) (h1 : C 1 = 1)
    (hmul : ∀ x y : EndW, C x * C y = C (x * y)) (k : ℕ) (a : Fin (2 * k) → P.group.E) :
    curvaturePow P W k (fun i => T (a i)) = C (curvaturePow P W k a) := by
  induction k with
  | zero => exact h1.symm
  | succ k ih =>
    exact pairedWedge_equivariant mulR _ (curvaturePow P W k) (curvature P W) T C C C ih hc
      (fun a b => hmul _ _) a

theorem characterAlt_equivariant (T : P.group.E → P.group.E) (C : EndW →L[ℝ] EndW)
    (hc : ∀ a, curvature P W (fun i => T (a i)) = C (curvature P W a)) (h1 : C 1 = 1)
    (hmul : ∀ x y : EndW, C x * C y = C (x * y)) (htr : ∀ (c : ℂ) (x : EndW),
      reTrace c (C x) = reTrace c x) (k : ℕ) (a : Fin (2 * k) → P.group.E) :
    characterAlt P W k (fun i => T (a i)) = characterAlt P W k a := by
  change reTrace _ (curvaturePow P W k (fun i => T (a i))) = reTrace _ (curvaturePow P W k a)
  rw [curvaturePow_equivariant P W T C hc h1 hmul, htr]

/-- `characterAlt` only depends on the `𝔭`-components. -/
theorem characterAlt_projection (k : ℕ) (a : Fin (2 * k) → P.group.E) :
    characterAlt P W k (fun i => tangentProjection P (a i)) = characterAlt P W k a :=
  characterAlt_equivariant P W _ (ContinuousLinearMap.id ℝ _)
    (curvature_equivariant P W _ id _ (tangentProjection_idem P) fun _ _ => rfl) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) k a

/-- `characterAlt` is invariant under `dσ`. -/
theorem characterAlt_dsigma (k : ℕ) (a : Fin (2 * k) → P.group.E) :
    characterAlt P W k (fun i => dsigma P (a i)) = characterAlt P W k a :=
  characterAlt_equivariant P W _ (ContinuousLinearMap.id ℝ _)
    (curvature_equivariant P W _ Neg.neg _ (tangentProjection_dsigma P) fun x y => by
      rw [map_neg, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
      rfl) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) k a

theorem characterAlt_horizontal (k : ℕ) (a a' : Fin (2 * k) → P.group.E)
    (h : ∀ i, a i - a' i ∈ sigmaEigenspace P 1) : characterAlt P W k a = characterAlt P W k a' := by
  rw [← characterAlt_projection P W k a, ← characterAlt_projection P W k a']
  congr 1
  funext i
  have := tangentProjection_fixed P _ (h i)
  rwa [map_sub, sub_eq_zero] at this

/-! ### Invariance under the isotropy group -/

section Semiconj
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners 𝕜 E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- The chain rule for `f ∘ c = c' ∘ f` at a fixed point of `c`. -/
theorem mfderiv_semiconj {f : M₁ → M₂} {c : M₁ → M₁} {c' : M₂ → M₂} {x : M₁} {y : M₂}
    (hf : MDifferentiableAt I₁ I₂ f x) (hc : MDifferentiableAt I₁ I₁ c x)
    (hc' : MDifferentiableAt I₂ I₂ c' y) (hx : c x = x) (hy : f x = y) (h : f ∘ c = c' ∘ f)
    (v : TangentSpace I₁ x) :
    mfderiv I₁ I₂ f x (mfderiv I₁ I₁ c x v) = mfderiv I₂ I₂ c' y (mfderiv I₁ I₂ f x v) := by
  have h1 := mfderiv_comp_apply_of_eq (I := I₁) (I' := I₁) (I'' := I₂) (g := f) (f := c) x
    hf hc hx v
  have h2 := mfderiv_comp_apply_of_eq (I := I₁) (I' := I₂) (I'' := I₂) (g := c') (f := f) x
    hc' hf hy v
  rw [h] at h1
  exact h1.symm.trans h2

end Semiconj

section Isotropy
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-- The differential at the identity of conjugation by `g`. -/
def adG (U : CompactLie) (g : U.G) : U.E →L[ℝ] U.E :=
  mfderiv (model U.E) (model U.E) (fun x : U.G => g * x * g⁻¹) 1

theorem conj_smooth (U : CompactLie) (g : U.G) :
    ContMDiff (model U.E) (model U.E) ∞ (fun x : U.G => g * x * g⁻¹) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

def conjMorphism (U : CompactLie) (g : U.G) :
    ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G where
  toMonoidHom := (MulAut.conj g).toMonoidHom
  contMDiff_toFun := conj_smooth U g

theorem adG_bracket (U : CompactLie) (g : U.G) (x y : U.E) :
    adG U g (groupBracket U x y) = groupBracket U (adG U g x) (adG U g y) := by
  have h := (conjMorphism U g).groupLieAlgebraMap_lie
    (x : GroupLieAlgebra (model U.E) U.G) (y : GroupLieAlgebra (model U.E) U.G)
  have e (z : U.E) : adG U g z =
      (conjMorphism U g).toMonoidHom.groupLieAlgebraMap (model U.E) (model U.E) z :=
    ((conjMorphism U g).toMonoidHom.groupLieAlgebraMap_apply (model U.E) z).symm
  exact (e _).trans (h.trans (congrArg₂ (groupBracket U) (e x).symm (e y).symm))

theorem adMap_eq (k₀ : P.group.G) : adMap P k₀ = adG P.group k₀ := rfl

theorem dsigma_adG (k₀ : P.group.G) (hk : P.sigma k₀ = k₀) (x : P.group.E) :
    dsigma P (adG P.group k₀ x) = adG P.group k₀ (dsigma P x) := by
  rw [dsigma_apply, dsigma_apply]
  exact mfderiv_semiconj (P.sigmaSmooth.mdifferentiable (by simp) _)
    ((conj_smooth P.group k₀).mdifferentiable (by simp) _)
    ((conj_smooth P.group k₀).mdifferentiable (by simp) _) (by simp) (map_one P.sigma)
    (by funext x; simp [hk]) x

theorem coverD_adG (kh : (spinCover P).H.G) (w : (spinCover P).H.E) :
    coverD P (adG (spinCover P).H kh w) = adG P.group ((spinCover P).q kh) (coverD P w) := by
  rw [coverD_apply, coverD_apply]
  exact mfderiv_semiconj ((spinCover P).smooth.mdifferentiable (by simp) _)
    ((conj_smooth _ kh).mdifferentiable (by simp) _)
    ((conj_smooth P.group _).mdifferentiable (by simp) _) (by simp) (map_one _)
    (by funext x; simp) w

theorem coverInverse_coverD (w : (spinCover P).H.E) : coverInverse P (coverD P w) = w :=
  LinearMap.congr_fun (Classical.choose_spec ((coverD P).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (coverD_injective P)))) w

theorem curvaturePairing_apply (x y : P.group.E) : curvaturePairing P W x y =
    (-(2 : ℝ)⁻¹) • mfderiv (model (spinCover P).H.E) 𝓘(ℝ, EndW) W.act 1
      (coverInverse P (groupBracket P.group x y)) := rfl

/-- Conjugation by `U` with inverse `Ui`, as a real-linear map. -/
def conjL (U Ui : EndW) : EndW →L[ℝ] EndW := (mulR U) ∘L (mulR (V := W.V)).flip Ui

theorem conjL_apply (U Ui x : EndW) : conjL P W U Ui x = U * (x * Ui) := rfl

theorem infinitesimal_adG (kh : (spinCover P).H.G) (w : (spinCover P).H.E) :
    mfderiv (model (spinCover P).H.E) 𝓘(ℝ, EndW) W.act 1 (adG (spinCover P).H kh w) =
      conjL P W (W.act kh) (W.act kh⁻¹)
        (mfderiv (model (spinCover P).H.E) 𝓘(ℝ, EndW) W.act 1 w) := by
  have hl : MDifferentiableAt 𝓘(ℝ, EndW) 𝓘(ℝ, EndW) (conjL P W (W.act kh) (W.act kh⁻¹)) 1 :=
    ((conjL P W (W.act kh) (W.act kh⁻¹)).contDiff (n := ∞)).contMDiff.mdifferentiable
      (by simp) _
  have h := mfderiv_semiconj (W.smooth.mdifferentiable (by simp) _)
    ((conj_smooth _ kh).mdifferentiable (by simp) _) hl (by simp) (map_one W.act)
    (by funext x; simp [conjL_apply, mul_assoc]) w
  refine h.trans ?_
  rw [(conjL P W (W.act kh) (W.act kh⁻¹)).hasFDerivAt.hasMFDerivAt.mfderiv]
  rfl

/-- `characterAlt` is invariant under the adjoint action of the isotropy group. -/
theorem characterAlt_isotropy (k₀ : P.group.G) (hk : P.sigma k₀ = k₀) (k : ℕ)
    (a : Fin (2 * k) → P.group.E) :
    characterAlt P W k (fun i => adMap P k₀ (a i)) = characterAlt P W k a := by
  obtain ⟨kh, hq⟩ := ((spinCover P).image k₀).mpr hk
  have hUi : W.act kh⁻¹ * W.act kh = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hU : W.act kh * W.act kh⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  refine characterAlt_equivariant P W _ (conjL P W (W.act kh) (W.act kh⁻¹))
    (curvature_equivariant P W _ (adMap P k₀) _ ?_ ?_) ?_ ?_ ?_ k a
  · intro x
    rw [tangentProjection_apply, tangentProjection_apply, map_smul, map_sub, adMap_eq,
      dsigma_adG P k₀ hk]
  · intro x y
    obtain ⟨w, hw⟩ : ∃ w, coverD P w =
        groupBracket P.group (tangentProjection P x) (tangentProjection P y) := by
      have := bracket_tangent_tangent P _ _ (tangentProjection_mem P x) (tangentProjection_mem P y)
      rw [← range_coverD] at this
      exact this
    rw [curvaturePairing_apply, curvaturePairing_apply, adMap_eq, ← adG_bracket, ← hw, ← hq,
      ← coverD_adG, coverInverse_coverD, coverInverse_coverD, infinitesimal_adG]
    exact ((conjL P W (W.act kh) (W.act kh⁻¹)).map_smul _ _).symm
  · rw [conjL_apply, one_mul, hU]
  · intro x y
    rw [conjL_apply, conjL_apply, conjL_apply]
    calc W.act kh * (x * W.act kh⁻¹) * (W.act kh * (y * W.act kh⁻¹))
        = W.act kh * (x * (W.act kh⁻¹ * W.act kh) * (y * W.act kh⁻¹)) := by noncomm_ring
      _ = W.act kh * (x * y * W.act kh⁻¹) := by rw [hUi]; noncomm_ring
  · intro c x
    rw [conjL_apply, reTrace_mul_comm, mul_assoc, hUi, mul_one]

end Isotropy

/-! ### The Chern–Weil forms are smooth and closed -/

theorem characterAlt_descending (k : ℕ) : IsDescending P (characterAlt P W k) :=
  ⟨characterAlt_horizontal P W k, fun k₀ hk a => characterAlt_isotropy P W k₀ hk k a⟩

theorem characterForm_smooth (k : ℕ) : IsSmoothForm (model X.E) ∞ (characterForm P W k) :=
  descended_smooth P (characterAlt_descending P W k)

theorem characterForm_closed (k : ℕ) :
    (⟨characterForm P W k, (characterForm_smooth P W k).mem_smoothBundleForms⟩ :
      SmoothForm (model X.E) X.M ℝ (2 * k)) ∈ closedForms (model X.E) X.M (2 * k) :=
  descended_closed P (characterAlt_descending P W k) (characterAlt_dsigma P W k) (even_two_mul k)

/-- The convention in `roughClass` is not used: the class of a Chern–Weil form is the class of a
smooth closed form. -/
theorem roughClass_characterForm (k : ℕ) : roughClass (characterForm P W k) =
    deRhamCohomology.mk (model X.E) (2 * k)
      ⟨⟨characterForm P W k, (characterForm_smooth P W k).mem_smoothBundleForms⟩,
        characterForm_closed P W k⟩ := by
  classical
  rw [roughClass, dif_pos (characterForm_smooth P W k)]
  exact closedClass_of_mem _

end CartanDetection
