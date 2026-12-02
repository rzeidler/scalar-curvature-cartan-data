module
public import CartanDetection.CharacterClasses
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import CartanDetection.Lib.SpinTransport

/-! Left-invariant forms on a compact Lie group are smooth; forms descended from horizontal,
isotropy-invariant alternating maps are smooth on the symmetric space. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module Bundle
open scoped Manifold ContDiff
namespace CartanDetection

/-- A left-invariant form is smooth. -/
theorem leftInvariantForm_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (H : CompactLie) (β : H.E [⋀^Fin k]→L[ℝ] F) :
    IsSmoothForm (model H.E) ∞ (leftInvariantForm H β) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  let I := model H.E
  have hf : ContMDiffAt (I.prod I) I ∞ (Function.uncurry fun (y h : H.G) => y⁻¹ * h) (x₀, id x₀) :=
    ((contMDiff_fst.inv).mul contMDiff_snd).contMDiffAt
  have hA := ContMDiffAt.mfderiv (m := ∞) (fun (y h : H.G) => y⁻¹ * h) id hf contMDiffAt_id
    (by simp)
  have hG : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y => β fun i =>
      inTangentCoordinates I I id (fun y : H.G => y⁻¹ * id y)
        (fun y => mfderiv I I (fun h : H.G => y⁻¹ * h) (id y)) x₀ y (v i)) x₀ := by
    apply β.toContinuousMultilinearMap.contDiff.comp_contMDiffAt
    rw [contMDiffAt_pi_module_iff]
    intro i
    exact (ContinuousLinearMap.apply ℝ H.E (v i)).contDiff.comp_contMDiffAt hA
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H.E x₀).open_source.mem_nhds (mem_chart_source H.E x₀)] with y hy
  have h1 : (fun y : H.G => y⁻¹ * id y) y ∈ (chartAt H.E ((fun y : H.G => y⁻¹ * id y) x₀)).source := by
    simp
  change β (fun i => mfderiv I I (fun h : H.G => y⁻¹ * h) y
    ((trivializationAt H.E (TangentSpace I) x₀).symmL ℝ y (v i))) = _
  congr 1
  funext i
  rw [inTangentCoordinates_eq id _ _ hy h1]
  have aux (a b : H.G) (ha : a = 1) (hb : b = 1) (w : H.E) :
      (tangentBundleCore I H.G).coordChange (achart H.E a) (achart H.E b) a w = w := by
    subst ha hb
    exact (tangentBundleCore I H.G).coordChange_self _ _ (mem_chart_source H.E _) w
  refine Eq.trans ?_ (aux (y⁻¹ * y) (x₀⁻¹ * x₀) (inv_mul_cancel y) (inv_mul_cancel x₀)
    (mfderiv I I (fun h : H.G => y⁻¹ * h) y
      ((tangentBundleCore I H.G).coordChange (achart H.E x₀) (achart H.E y) y (v i)))).symm
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  rfl

section Descent
variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "IX" => model X.E

/-- The differential at the identity of conjugation by `k₀`. -/
def adMap (k₀ : P.group.G) : P.group.E →L[ℝ] P.group.E :=
  mfderiv IG IG (fun x : P.group.G => k₀ * x * k₀⁻¹) 1

/-- The conditions under which the left-invariant extension of `β` descends to `X`. -/
structure IsDescending {k : ℕ} (β : P.group.E [⋀^Fin k]→L[ℝ] ℝ) : Prop where
  horizontal : ∀ a a' : Fin k → P.group.E, (∀ i, a i - a' i ∈ sigmaEigenspace P 1) → β a = β a'
  isotropy : ∀ k₀ : P.group.G, P.sigma k₀ = k₀ → ∀ a : Fin k → P.group.E,
    β (fun i => adMap P k₀ (a i)) = β a

/-- Left translation to the identity. -/
def toIdentity (g : P.group.G) : TangentSpace IG g →L[ℝ] P.group.E :=
  mfderiv IG IG (fun h : P.group.G => g⁻¹ * h) g

theorem mfderiv_proj_eq (g : P.group.G) (v : TangentSpace IG g) :
    (mfderiv IG IX P.proj g v : X.E) = projD P g (toIdentity P g v) := by
  have hl : ContMDiff IG IG ∞ (fun h : P.group.G => g⁻¹ * h) := contMDiff_const.mul contMDiff_id
  have hp : ContMDiff IG IX ∞ (fun h : P.group.G => P.proj (g * h)) :=
    P.projSmooth.comp (contMDiff_const.mul contMDiff_id)
  have h := mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IX)
    (g := fun h : P.group.G => P.proj (g * h)) (f := fun h : P.group.G => g⁻¹ * h) g
    (hp.mdifferentiable (by simp) _) (hl.mdifferentiable (by simp) _) (inv_mul_cancel g) v
  have he : (fun h : P.group.G => P.proj (g * h)) ∘ (fun h : P.group.G => g⁻¹ * h) = P.proj := by
    funext h; simp
  rw [he] at h
  exact h

theorem projD_mul_fixed (g h : P.group.G) (hk : P.sigma (g⁻¹ * h) = g⁻¹ * h) (b : P.group.E) :
    (projD P h b : X.E) = projD P g (adMap P (g⁻¹ * h) b) := by
  have hc : ContMDiff IG IG ∞ (fun x : P.group.G => g⁻¹ * h * x * (g⁻¹ * h)⁻¹) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hp : ContMDiff IG IX ∞ (fun x : P.group.G => P.proj (g * x)) :=
    P.projSmooth.comp (contMDiff_const.mul contMDiff_id)
  have he : (fun x : P.group.G => P.proj (g * x)) ∘
      (fun x : P.group.G => g⁻¹ * h * x * (g⁻¹ * h)⁻¹) = fun x => P.proj (h * x) := by
    funext x
    apply (P.fiber _ _).mpr
    have : (g * (g⁻¹ * h * x * (g⁻¹ * h)⁻¹))⁻¹ * (h * x) = g⁻¹ * h := by group
    rw [this, hk]
  have h1 := mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IX)
    (g := fun x : P.group.G => P.proj (g * x))
    (f := fun x : P.group.G => g⁻¹ * h * x * (g⁻¹ * h)⁻¹) 1
    (hp.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _)
    (show g⁻¹ * h * 1 * (g⁻¹ * h)⁻¹ = (1 : P.group.G) by simp) b
  rw [he] at h1
  exact h1

theorem leftInvariantForm_isBasic {k : ℕ} {β : P.group.E [⋀^Fin k]→L[ℝ] ℝ}
    (hβ : IsDescending P β) :
    RoughForm.IsBasic (I := IG) IX P.proj (leftInvariantForm P.group β) := by
  rw [RoughForm.isBasic_iff]
  intro g h hgh v w hvw
  have hk := (P.fiber g h).mp hgh
  change β (fun i => toIdentity P g (v i)) = β (fun i => toIdentity P h (w i))
  rw [← hβ.isotropy _ hk (fun i => toIdentity P h (w i))]
  apply hβ.horizontal
  intro i
  rw [← projD_eq_zero_iff P g]
  have h1 := mfderiv_proj_eq P g (v i)
  have h2 := mfderiv_proj_eq P h (w i)
  have h3 := projD_mul_fixed P g h hk (toIdentity P h (w i))
  have h4 : (mfderiv IG IX P.proj g (v i) : X.E) = mfderiv IG IX P.proj h (w i) := hvw i
  rw [map_sub, sub_eq_zero]
  exact (h1.symm.trans h4).trans (h2.trans h3)

variable {k : ℕ} {β : P.group.E [⋀^Fin k]→L[ℝ] ℝ}

/-- The form on `X` descended from the left-invariant extension of `β`. -/
abbrev descended (β : P.group.E [⋀^Fin k]→L[ℝ] ℝ) : RoughForm IX X.M ℝ k :=
  RoughForm.descendedForm (I := IG) IX P.proj (leftInvariantForm P.group β)

theorem mpullback_descended (hβ : IsDescending P β) :
    mpullback IG IX P.proj (descended P β) = leftInvariantForm P.group β :=
  (leftInvariantForm_isBasic P hβ).mpullback_descendedForm fun x =>
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
      (P.projection_submersion.surjective_mfderiv (by simp) x)

theorem descended_smooth (hβ : IsDescending P β) : IsSmoothForm IX ∞ (descended P β) :=
  (P.projection_submersion.isSmoothForm_mpullback_iff P.onto (by simp)).mp (by
    rw [mpullback_descended P hβ]
    exact leftInvariantForm_smooth _ _)

theorem eval_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (ψ : RoughForm IX X.M F n) {x y : X.M} (h : x = y) (v : Fin n → TangentSpace IX x)
    (w : Fin n → TangentSpace IX y) (hvw : ∀ i, (v i : X.E) = w i) : ψ x v = ψ y w := by
  subst h
  exact congrArg _ (funext hvw)

/-- The symmetry `h ↦ g σ(g⁻¹h)` of `G` fixing `g`. -/
def reflect (g h : P.group.G) : P.group.G := g * P.sigma (g⁻¹ * h)

theorem reflect_smooth (g : P.group.G) : ContMDiff IG IG ∞ (reflect P g) :=
  contMDiff_const.mul (P.sigmaSmooth.comp (contMDiff_const.mul contMDiff_id))

theorem reflect_self (g : P.group.G) : reflect P g g = g := by simp [reflect]

theorem toIdentity_reflect (g h : P.group.G) (v : TangentSpace IG h) :
    toIdentity P (reflect P g h) (mfderiv IG IG (reflect P g) h v) =
      dsigma P (toIdentity P h v) := by
  have hl (a : P.group.G) : ContMDiff IG IG ∞ (fun x : P.group.G => a⁻¹ * x) :=
    contMDiff_const.mul contMDiff_id
  have he : (fun x : P.group.G => (reflect P g h)⁻¹ * x) ∘ reflect P g =
      P.sigma ∘ (fun x : P.group.G => h⁻¹ * x) := by
    funext x
    simp only [Function.comp_apply, reflect, map_mul, map_inv]
    group
  have h1 := mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IG)
    (g := fun x : P.group.G => (reflect P g h)⁻¹ * x) (f := reflect P g) h
    ((hl _).mdifferentiable (by simp) _) ((reflect_smooth P g).mdifferentiable (by simp) _) rfl v
  have h2 := mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IG)
    (g := P.sigma) (f := fun x : P.group.G => h⁻¹ * x) h
    (P.sigmaSmooth.mdifferentiable (by simp) _) ((hl h).mdifferentiable (by simp) _)
    (inv_mul_cancel h) v
  rw [he] at h1
  rw [dsigma_apply]
  exact h1.symm.trans h2

theorem projD_dsigma (g : P.group.G) (c : P.group.E) :
    (projD P g (dsigma P c) : X.E) = -projD P g c := by
  obtain ⟨a, ha, b, hb, rfl⟩ := fixed_add_tangent P c
  rw [map_add, map_add, map_add, (mem_sigmaEigenspace_one P a).mp ha,
    (mem_sigmaEigenspace_neg P b).mp hb, map_neg, projD_fixed P g a ha, zero_add, zero_add]

theorem projD_congr {g g' : P.group.G} (h : g' = g) (c : P.group.E) :
    (projD P g' c : X.E) = projD P g c := by
  subst h
  rfl

/-- A descending, `σ`-invariant alternating map of even degree gives a closed form on `X`. -/
theorem descended_closed (hβ : IsDescending P β) (hσ : ∀ a : Fin k → P.group.E,
    β (fun i => dsigma P (a i)) = β a) (hk : Even k) :
    (⟨descended P β, (descended_smooth P hβ).mem_smoothBundleForms⟩ :
      SmoothForm IX X.M ℝ k) ∈ closedForms IX X.M k := by
  let φs : SmoothForm IX X.M ℝ k := ⟨descended P β, (descended_smooth P hβ).mem_smoothBundleForms⟩
  let αs : SmoothForm IG P.group.G ℝ k :=
    ⟨leftInvariantForm P.group β, (leftInvariantForm_smooth _ _).mem_smoothBundleForms⟩
  have hpull : SmoothForm.mpullback P.proj P.projSmooth φs = αs :=
    Subtype.ext (by rw [SmoothForm.coe_mpullback]; exact mpullback_descended P hβ)
  let ps := mextDerivₗ IX k φs
  let om := mextDerivₗ IG k αs
  have hom : om = SmoothForm.mpullback P.proj P.projSmooth ps := by
    rw [← SmoothForm.mextDerivₗ_mpullback, hpull]
  have hα (g : P.group.G) : SmoothForm.mpullback (reflect P g) (reflect_smooth P g) αs = αs := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback]
    funext h
    ext v
    rw [mpullback_apply]
    change β (fun i => toIdentity P (reflect P g h) (mfderiv IG IG (reflect P g) h (v i))) =
      β (fun i => toIdentity P h (v i))
    simp only [toIdentity_reflect]
    exact hσ _
  have hom' (g : P.group.G) : SmoothForm.mpullback (reflect P g) (reflect_smooth P g) om = om := by
    rw [← SmoothForm.mextDerivₗ_mpullback, hα]
  have e1 (g : P.group.G) (v : Fin (k + 1) → TangentSpace IG g) :
      om.1 g v = ps.1 (P.proj g) (fun i => mfderiv IG IX P.proj g (v i)) := by
    rw [hom, SmoothForm.coe_mpullback]
    exact mpullback_apply P.proj ps.1 g v
  have hzero (g : P.group.G) (v : Fin (k + 1) → TangentSpace IG g) : om.1 g v = 0 := by
    have e2 : om.1 g v = om.1 (reflect P g g) (fun i => mfderiv IG IG (reflect P g) g (v i)) := by
      conv_lhs => rw [← hom' g, SmoothForm.coe_mpullback]
      exact mpullback_apply (reflect P g) om.1 g v
    rw [e1 g v, e1 (reflect P g g) _] at e2
    have e4 : ps.1 (P.proj (reflect P g g))
        (fun i => mfderiv IG IX P.proj (reflect P g g) (mfderiv IG IG (reflect P g) g (v i))) =
        ps.1 (P.proj g) (fun i => -mfderiv IG IX P.proj g (v i)) := by
      apply eval_congr ps.1 (congrArg P.proj (reflect_self P g))
      intro i
      rw [mfderiv_proj_eq, toIdentity_reflect, projD_dsigma, mfderiv_proj_eq]
      exact congrArg Neg.neg (projD_congr P (reflect_self P g) _)
    have e6 := (ps.1 (P.proj g)).toContinuousMultilinearMap.map_smul_univ
      (fun _ : Fin (k + 1) => (-1 : ℝ)) (fun i => mfderiv IG IX P.proj g (v i))
    have hodd : Odd (k + 1) := hk.add_one
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hodd.neg_one_pow,
      neg_one_smul] at e6
    rw [e1]
    have e5 : ps.1 (P.proj g) (fun i => mfderiv IG IX P.proj g (v i)) =
        -ps.1 (P.proj g) (fun i => mfderiv IG IX P.proj g (v i)) :=
      (e2.trans e4).trans e6
    linarith
  have hclosed : αs.IsClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
    apply Subtype.ext
    funext g
    ext v
    exact hzero g v
  rw [← hpull] at hclosed
  exact (mem_closedForms IX φs).mpr ((SmoothForm.isClosed_def φs).mp
    ((P.projection_submersion.isClosed_mpullback_iff P.onto).mp hclosed))

end Descent

end CartanDetection
