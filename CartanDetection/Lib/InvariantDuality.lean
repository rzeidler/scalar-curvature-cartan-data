module
public import CartanDetection.Lib.CharacterInvariance
public import CartanDetection.Lib.FlagDescent
public import CartanDetection.Lib.IsotropyAction
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm

/-! Invariant forms on the symmetric space: forms descended from horizontal, isotropy-invariant
alternating maps are closed in every degree, are stable under sums, scalar multiples and wedge
products, and satisfy Poincaré duality: every nonzero one has a complementary one such that the
wedge is nowhere zero. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module Bundle
open scoped Manifold ContDiff
namespace CartanDetection

variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "IX" => model X.E

/-! ### Closedness in all degrees -/

/-- A horizontal alternating map of degree `k` is multiplied by `(-1)^k` under `dσ`. -/
theorem IsDescending.map_dsigma {k : ℕ} {β : P.group.E [⋀^Fin k]→L[ℝ] ℝ} (hβ : IsDescending P β)
    (a : Fin k → P.group.E) : β (fun i => dsigma P (a i)) = (-1 : ℝ) ^ k * β a := by
  have h1 : β (fun i => dsigma P (a i)) = β (fun i => (-1 : ℝ) • a i) := by
    apply hβ.horizontal
    intro i
    rw [mem_sigmaEigenspace_one, neg_one_smul, sub_neg_eq_add, map_add, dsigma_dsigma, add_comm]
  have h2 := β.toContinuousMultilinearMap.map_smul_univ (fun _ : Fin k => (-1 : ℝ)) a
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  exact h1.trans h2

/-- A descending alternating map of any degree gives a closed form on `X`. -/
theorem descended_closed_all {k : ℕ} {β : P.group.E [⋀^Fin k]→L[ℝ] ℝ} (hβ : IsDescending P β) :
    (⟨descended P β, (descended_smooth P hβ).mem_smoothBundleForms⟩ :
      SmoothForm (model X.E) X.M ℝ k) ∈ closedForms (model X.E) X.M k := by
  let φs : SmoothForm IX X.M ℝ k := ⟨descended P β, (descended_smooth P hβ).mem_smoothBundleForms⟩
  let αs : SmoothForm IG P.group.G ℝ k :=
    ⟨leftInvariantForm P.group β, (leftInvariantForm_smooth _ _).mem_smoothBundleForms⟩
  let c : ℝ := (-1 : ℝ) ^ k
  have hc : c * c = 1 := by
    change (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1
    rw [← mul_pow]; simp
  have hpull : SmoothForm.mpullback P.proj P.projSmooth φs = αs :=
    Subtype.ext (by rw [SmoothForm.coe_mpullback]; exact mpullback_descended P hβ)
  let ps := mextDerivₗ IX k φs
  let om := mextDerivₗ IG k αs
  have hom : om = SmoothForm.mpullback P.proj P.projSmooth ps := by
    rw [← SmoothForm.mextDerivₗ_mpullback, hpull]
  have hα (g : P.group.G) :
      SmoothForm.mpullback (reflect P g) (reflect_smooth P g) αs = c • αs := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback]
    funext h
    ext v
    rw [mpullback_apply]
    change β (fun i => toIdentity P (reflect P g h) (mfderiv IG IG (reflect P g) h (v i))) =
      c * β (fun i => toIdentity P h (v i))
    simp only [toIdentity_reflect]
    exact hβ.map_dsigma P _
  have hom' (g : P.group.G) :
      SmoothForm.mpullback (reflect P g) (reflect_smooth P g) om = c • om := by
    rw [← SmoothForm.mextDerivₗ_mpullback, hα, map_smul]
  have e1 (g : P.group.G) (v : Fin (k + 1) → TangentSpace IG g) :
      om.1 g v = ps.1 (P.proj g) (fun i => mfderiv IG IX P.proj g (v i)) := by
    rw [hom, SmoothForm.coe_mpullback]
    exact mpullback_apply P.proj ps.1 g v
  have hzero (g : P.group.G) (v : Fin (k + 1) → TangentSpace IG g) : om.1 g v = 0 := by
    have e2 : c * om.1 g v =
        om.1 (reflect P g g) (fun i => mfderiv IG IG (reflect P g) g (v i)) := by
      have h0 : (c • om).1 g v = c * om.1 g v := rfl
      rw [← h0, ← hom' g, SmoothForm.coe_mpullback]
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
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_one_smul, pow_succ,
      smul_eq_mul] at e6
    rw [e1]
    have e5 : c * ps.1 (P.proj g) (fun i => mfderiv IG IX P.proj g (v i)) =
        c * -1 * ps.1 (P.proj g) (fun i => mfderiv IG IX P.proj g (v i)) :=
      (e2.trans e4).trans e6
    have e7 : c * (c * ps.1 (P.proj g) (fun i => mfderiv IG IX P.proj g (v i))) =
        c * (c * -1 * ps.1 (P.proj g) (fun i => mfderiv IG IX P.proj g (v i))) :=
      congrArg (c * ·) e5
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hc] at e7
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

/-! ### Sums, scalar multiples and wedge products -/

section Algebra
variable {k l : ℕ} {β β' : P.group.E [⋀^Fin k]→L[ℝ] ℝ} {γ : P.group.E [⋀^Fin l]→L[ℝ] ℝ}

theorem IsDescending.zero : IsDescending P (0 : P.group.E [⋀^Fin k]→L[ℝ] ℝ) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem IsDescending.add (hβ : IsDescending P β) (hβ' : IsDescending P β') :
    IsDescending P (β + β') :=
  ⟨fun a a' h => congrArg₂ (· + ·) (hβ.horizontal a a' h) (hβ'.horizontal a a' h),
    fun k₀ hk a => congrArg₂ (· + ·) (hβ.isotropy k₀ hk a) (hβ'.isotropy k₀ hk a)⟩

theorem IsDescending.smul (c : ℝ) (hβ : IsDescending P β) : IsDescending P (c • β) :=
  ⟨fun a a' h => congrArg (c • ·) (hβ.horizontal a a' h),
    fun k₀ hk a => congrArg (c • ·) (hβ.isotropy k₀ hk a)⟩

theorem IsDescending.neg (hβ : IsDescending P β) : IsDescending P (-β) :=
  ⟨fun a a' h => congrArg Neg.neg (hβ.horizontal a a' h),
    fun k₀ hk a => congrArg Neg.neg (hβ.isotropy k₀ hk a)⟩

/-- The wedge of two descending alternating maps is descending. -/
theorem IsDescending.wedge (hβ : IsDescending P β) (hγ : IsDescending P γ) :
    IsDescending P (β.wedge γ) := by
  constructor
  · intro a a' h
    rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply,
      ContinuousAlternatingMap.pairedWedge_apply]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hβ.horizontal (fun i => a (σ (Fin.castAdd l i))) (fun i => a' (σ (Fin.castAdd l i)))
      (fun i => h _), hγ.horizontal (fun j => a (σ (Fin.natAdd k j)))
      (fun j => a' (σ (Fin.natAdd k j))) (fun j => h _)]
  · intro k₀ hk a
    rw [ContinuousAlternatingMap.wedge_def]
    exact pairedWedge_equivariant (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β γ (adMap P k₀) id id
      (ContinuousLinearMap.id ℝ ℝ) (hβ.isotropy k₀ hk) (hγ.isotropy k₀ hk) (fun _ _ => rfl) a

theorem proj_mfderiv_surjective (g : P.group.G) :
    Function.Surjective (mfderiv IG IX P.proj g) :=
  P.projection_submersion.surjective_mfderiv (by simp) g

theorem leftInvariantForm_add (β β' : P.group.E [⋀^Fin k]→L[ℝ] ℝ) :
    leftInvariantForm P.group (β + β') =
      leftInvariantForm P.group β + leftInvariantForm P.group β' := rfl

theorem leftInvariantForm_smul (c : ℝ) (β : P.group.E [⋀^Fin k]→L[ℝ] ℝ) :
    leftInvariantForm P.group (c • β) = c • leftInvariantForm P.group β := rfl

/-- The wedge of left-invariant forms is the left-invariant form of the algebraic wedge. -/
theorem leftInvariantForm_wedge (β : P.group.E [⋀^Fin k]→L[ℝ] ℝ)
    (γ : P.group.E [⋀^Fin l]→L[ℝ] ℝ) :
    RoughForm.wedge (leftInvariantForm P.group β) (leftInvariantForm P.group γ) =
      leftInvariantForm P.group (β.wedge γ) := by
  funext g
  ext v
  rw [RoughForm.wedge_apply]
  change _ = (β.wedge γ) (fun i => toIdentity P g (v i))
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  rfl

/-- `descended` is additive on descending alternating maps. -/
theorem descended_add (hβ : IsDescending P β) (hβ' : IsDescending P β') :
    descended P (β + β') = descended P β + descended P β' := by
  apply mpullback_injective_of_surjective (I := IG) (I' := IX) P.onto (proj_mfderiv_surjective P)
  rw [mpullback_add, mpullback_descended P hβ, mpullback_descended P hβ',
    mpullback_descended P (hβ.add P hβ')]
  rfl

/-- `descended` commutes with scalar multiplication on descending alternating maps. -/
theorem descended_smul (c : ℝ) (hβ : IsDescending P β) :
    descended P (c • β) = c • descended P β := by
  apply mpullback_injective_of_surjective (I := IG) (I' := IX) P.onto (proj_mfderiv_surjective P)
  rw [mpullback_smul, mpullback_descended P hβ, mpullback_descended P (hβ.smul P c)]
  rfl

/-- The wedge of descended forms is the descended form of the algebraic wedge (rough forms). -/
theorem descended_wedge_rough (hβ : IsDescending P β) (hγ : IsDescending P γ) :
    RoughForm.wedge (descended P β) (descended P γ) = descended P (β.wedge γ) := by
  apply mpullback_injective_of_surjective (I := IG) (I' := IX) P.onto (proj_mfderiv_surjective P)
  rw [mpullback_wedge, mpullback_descended P hβ, mpullback_descended P hγ,
    mpullback_descended P (hβ.wedge P hγ)]
  exact leftInvariantForm_wedge P β γ

/-- The wedge of descended forms is the descended form of the algebraic wedge. -/
theorem descended_wedge (hβ : IsDescending P β) (hγ : IsDescending P γ) :
    SmoothForm.wedge
      (⟨descended P β, (descended_smooth P hβ).mem_smoothBundleForms⟩ :
        SmoothForm (model X.E) X.M ℝ k)
      (⟨descended P γ, (descended_smooth P hγ).mem_smoothBundleForms⟩ :
        SmoothForm (model X.E) X.M ℝ l) =
      ⟨descended P (β.wedge γ), (descended_smooth P (hβ.wedge P hγ)).mem_smoothBundleForms⟩ :=
  Subtype.ext ((SmoothForm.coe_wedge _ _).trans (descended_wedge_rough P hβ hγ))

end Algebra

/-! ### The Hodge star commutes with orientation preserving isometries -/

section HodgeEquivariance
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)]

/-- The Hodge star of alternating forms commutes with pullback along an orientation preserving
linear isometric equivalence. -/
theorem formHodgeStar_comp_isometry (o : Orientation ℝ V (Fin n)) (φ : V ≃ₗᵢ[ℝ] V)
    (hφ : Orientation.map (Fin n) φ.toLinearEquiv o = o) {k l : ℕ} (hkl : k + l = finrank ℝ V)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (o.formHodgeStar hkl α).compContinuousLinearMap φ.toLinearIsometry.toContinuousLinearMap =
      o.formHodgeStar hkl
        (α.compContinuousLinearMap φ.toLinearIsometry.toContinuousLinearMap) := by
  obtain ⟨a', ha'⟩ := (alternatingFormEquiv V k).surjective
    (α.compContinuousLinearMap φ.toLinearIsometry.toContinuousLinearMap)
  have h1 := LinearIsometry.alternatingFormEquiv_map φ.toLinearIsometry a'
  have hα : alternatingFormEquiv V k (exteriorPower.map k φ.toLinearIsometry.toLinearMap a') =
      α := by
    ext v
    have h2 := DFunLike.congr_fun (h1.trans ha') (fun i => φ.symm (v i))
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h2
    have e : (⇑φ.toLinearIsometry.toContinuousLinearMap ∘ fun i => φ.symm (v i)) = v := by
      funext i
      exact φ.apply_symm_apply (v i)
    rw [e] at h2
    exact h2
  have h3 := o.hodgeStar_map φ hkl hkl a'
  rw [hφ] at h3
  rw [← ha', ← hα, Orientation.formHodgeStar_alternatingFormEquiv,
    Orientation.formHodgeStar_alternatingFormEquiv]
  exact (congrArg (fun y => (alternatingFormEquiv V l y).compContinuousLinearMap
    φ.toLinearIsometry.toContinuousLinearMap) h3).trans
    (LinearIsometry.alternatingFormEquiv_map φ.toLinearIsometry _)

/-- The wedge commutes with pullback along a continuous linear map. -/
theorem wedge_compContinuousLinearMap {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {k l : ℕ} (α : E₂ [⋀^Fin k]→L[ℝ] ℝ)
    (η : E₂ [⋀^Fin l]→L[ℝ] ℝ) (f : E₁ →L[ℝ] E₂) :
    (α.compContinuousLinearMap f).wedge (η.compContinuousLinearMap f) =
      (α.wedge η).compContinuousLinearMap f := by
  ext v
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_apply]
  rfl

end HodgeEquivariance

/-! ### The horizontal space as an inner product space -/

section Horizontal

/-- The horizontal space `𝔭`, the `-1` eigenspace of `dσ`, with the inner product `P.B`. -/
def Horiz : Type := sigmaEigenspace P (-1)

/-- The underlying vector of the Lie algebra. -/
def Horiz.val (v : Horiz P) : P.group.E := Subtype.val (p := (· ∈ sigmaEigenspace P (-1))) v

/-- The inner product `P.B` as a bilinear form on the model space of the Lie algebra. -/
def lieB : LinearMap.BilinForm ℝ P.group.E := P.B

theorem lieB_symm (v w : P.group.E) : lieB P v w = lieB P w v := P.symmB v w

theorem lieB_pos (v : P.group.E) (hv : v ≠ 0) : 0 < lieB P v v := P.posB v hv

/-- The vector space structure of the horizontal space (auxiliary). -/
@[reducible] def Horiz.addCommGroup : AddCommGroup (Horiz P) :=
  inferInstanceAs (AddCommGroup (sigmaEigenspace P (-1)))

/-- The vector space structure of the horizontal space (auxiliary). -/
@[reducible] def Horiz.module : letI := Horiz.addCommGroup P; Module ℝ (Horiz P) :=
  inferInstanceAs (Module ℝ (sigmaEigenspace P (-1)))

/-- The inner product `P.B` on the horizontal space. -/
@[reducible] def horizCore : letI := Horiz.addCommGroup P; letI := Horiz.module P
    InnerProductSpace.Core ℝ (Horiz P) :=
  letI := Horiz.addCommGroup P
  letI := Horiz.module P
  { inner := fun v w => lieB P v.val w.val
    conj_inner_symm := fun v w => lieB_symm P _ _
    re_inner_nonneg := fun v => by
      change 0 ≤ lieB P v.val v.val
      by_cases h : v.val = 0
      · rw [h]; simp
      · exact (lieB_pos P _ h).le
    add_left := fun u v w => by
      change lieB P (u.val + v.val) w.val = _
      rw [map_add]; rfl
    smul_left := fun u v r => by
      change lieB P (r • u.val) v.val = r * lieB P u.val v.val
      rw [map_smul]; rfl
    definite := fun v h => by
      by_contra hv
      have h0 : v.val ≠ 0 := fun h0 => hv (Subtype.ext h0)
      exact (lieB_pos P _ h0).ne' h }

instance : NormedAddCommGroup (Horiz P) :=
  letI := Horiz.addCommGroup P
  letI := Horiz.module P
  (horizCore P).toNormedAddCommGroup

instance : InnerProductSpace ℝ (Horiz P) :=
  letI := Horiz.addCommGroup P
  letI := Horiz.module P
  InnerProductSpace.ofCore (horizCore P).toCore

instance : FiniteDimensional ℝ (Horiz P) :=
  inferInstanceAs (FiniteDimensional ℝ (sigmaEigenspace P (-1)))

/-- The inclusion of the horizontal space as a linear map. -/
def horizInclₗ : Horiz P →ₗ[ℝ] P.group.E := (sigmaEigenspace P (-1)).subtype

/-- The projection onto the horizontal space as a linear map. -/
def horizProjₗ : P.group.E →ₗ[ℝ] Horiz P :=
  (tangentProjection P).toLinearMap.codRestrict (sigmaEigenspace P (-1)) (tangentProjection_mem P)

theorem horizInclₗ_mem (v : Horiz P) : horizInclₗ P v ∈ sigmaEigenspace P (-1) :=
  Subtype.property (p := (· ∈ sigmaEigenspace P (-1))) v

theorem horizInclₗ_injective : Function.Injective (horizInclₗ P) :=
  Subtype.val_injective (p := (· ∈ sigmaEigenspace P (-1)))

theorem horizInclₗ_projₗ (x : P.group.E) :
    horizInclₗ P (horizProjₗ P x) = tangentProjection P x := rfl

theorem tangentProjection_tangent (x : P.group.E) (hx : x ∈ sigmaEigenspace P (-1)) :
    tangentProjection P x = x := by
  rw [tangentProjection_apply, (mem_sigmaEigenspace_neg P x).mp hx]
  module

theorem horizProjₗ_inclₗ (v : Horiz P) : horizProjₗ P (horizInclₗ P v) = v :=
  horizInclₗ_injective P (tangentProjection_tangent P _ (horizInclₗ_mem P v))

theorem sub_tangentProjection_mem (x : P.group.E) :
    x - tangentProjection P x ∈ sigmaEigenspace P 1 := by
  rw [mem_sigmaEigenspace_one, tangentProjection_apply, map_sub, map_smul, map_sub,
    dsigma_dsigma]
  module

theorem horizProjₗ_eq_of_sub_mem {x y : P.group.E} (h : x - y ∈ sigmaEigenspace P 1) :
    horizProjₗ P x = horizProjₗ P y := by
  apply horizInclₗ_injective P
  rw [horizInclₗ_projₗ, horizInclₗ_projₗ, ← sub_eq_zero, ← map_sub]
  exact tangentProjection_fixed P _ h

theorem horiz_inner (v w : Horiz P) :
    inner ℝ v w = lieB P (horizInclₗ P v) (horizInclₗ P w) := rfl

/-- The inclusion of the horizontal space. -/
def horizIncl : Horiz P →L[ℝ] P.group.E := LinearMap.toContinuousLinearMap (horizInclₗ P)

/-- The projection onto the horizontal space along the fixed space of `dσ`. -/
def horizProj : P.group.E →L[ℝ] Horiz P := LinearMap.toContinuousLinearMap (horizProjₗ P)

theorem horizProj_incl (v : Horiz P) : horizProj P (horizIncl P v) = v := horizProjₗ_inclₗ P v

theorem horizIncl_proj (x : P.group.E) : horizIncl P (horizProj P x) = tangentProjection P x := rfl

/-- The horizontal space has the dimension of the symmetric space. -/
theorem finrank_horiz : finrank ℝ (Horiz P) = finrank ℝ X.E := by
  let D : Horiz P →ₗ[ℝ] TangentSpace IX (P.proj (1 * 1)) :=
    (projD P 1).toLinearMap ∘ₗ horizInclₗ P
  have hinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact horizInclₗ_injective P ((projD_tangent_injective P 1 _ (horizInclₗ_mem P v) hv).trans
      (map_zero _).symm)
  have hsurj : Function.Surjective D := by
    intro w
    obtain ⟨x', hx⟩ := (P.horizontalIsometry 1).1 w
    let x : P.group.E := x'
    refine ⟨horizProjₗ P x, ?_⟩
    have h1 : projD P 1 (x - tangentProjection P x) = 0 :=
      projD_fixed P 1 _ (sub_tangentProjection_mem P x)
    rw [map_sub, sub_eq_zero] at h1
    exact h1.symm.trans hx
  exact (LinearEquiv.ofBijective D ⟨hinj, hsurj⟩).finrank_eq

/-- A horizontal alternating map is the pullback of its restriction to the horizontal space. -/
theorem IsDescending.eq_comp_horizProj {k : ℕ} {β : P.group.E [⋀^Fin k]→L[ℝ] ℝ}
    (hβ : IsDescending P β) :
    β = (β.compContinuousLinearMap (horizIncl P)).compContinuousLinearMap (horizProj P) := by
  ext a
  exact hβ.horizontal a (fun i => tangentProjection P (a i))
    (fun i => sub_tangentProjection_mem P (a i))

/-- The isotropy action on the horizontal space. -/
def horizAdₗ (k₀ : P.group.G) : Horiz P →ₗ[ℝ] Horiz P :=
  horizProjₗ P ∘ₗ (adMap P k₀).toLinearMap ∘ₗ horizInclₗ P

theorem tangentProjection_adMap (k₀ : P.group.G) (hk : P.sigma k₀ = k₀) (x : P.group.E) :
    tangentProjection P (adMap P k₀ x) = adMap P k₀ (tangentProjection P x) := by
  rw [tangentProjection_apply, tangentProjection_apply, adMap_eq, dsigma_adG P k₀ hk, map_smul,
    map_sub]

theorem horizInclₗ_adₗ (k₀ : P.group.G) (hk : P.sigma k₀ = k₀) (v : Horiz P) :
    horizInclₗ P (horizAdₗ P k₀ v) = adMap P k₀ (horizInclₗ P v) :=
  (tangentProjection_adMap P k₀ hk _).trans
    (congrArg (adMap P k₀) (tangentProjection_tangent P _ (horizInclₗ_mem P v)))

theorem horizProjₗ_adMap (k₀ : P.group.G) (hk : P.sigma k₀ = k₀) (x : P.group.E) :
    horizProjₗ P (adMap P k₀ x) = horizAdₗ P k₀ (horizProjₗ P x) := by
  apply horizInclₗ_injective P
  rw [horizInclₗ_adₗ P k₀ hk, horizInclₗ_projₗ, horizInclₗ_projₗ]
  exact tangentProjection_adMap P k₀ hk x

theorem horizAdₗ_inner (k₀ : P.group.G) (hk : P.sigma k₀ = k₀) (v w : Horiz P) :
    inner ℝ (horizAdₗ P k₀ v) (horizAdₗ P k₀ w) = inner ℝ v w := by
  rw [horiz_inner, horiz_inner, horizInclₗ_adₗ P k₀ hk, horizInclₗ_adₗ P k₀ hk]
  exact P.adInvariant k₀ _ _

/-- The isotropy action on the horizontal space has determinant one. -/
theorem horizAdₗ_det (k₀ : P.group.G) (hk : P.sigma k₀ = k₀) :
    LinearMap.det (horizAdₗ P k₀) = 1 := by
  let κ : P.isotropy := ⟨k₀, hk⟩
  have he : horizAdₗ P k₀ = (P.isotropyEquiv κ).toLinearMap := by
    apply LinearMap.ext
    intro v
    apply horizInclₗ_injective P
    rw [horizInclₗ_adₗ P k₀ hk]
    change adMap P k₀ (horizInclₗ P v) = P.adj k₀ (horizInclₗ P v)
    have h1 := adjointContinuousLinearMap_apply (I := model P.group.E) k₀ (horizInclₗ P v)
    have hf : ⇑(conjDiffeomorph (I := model P.group.E) (n := 1) k₀) =
        fun h => k₀ * h * k₀⁻¹ := funext (conjDiffeomorph_apply k₀)
    rw [hf] at h1
    exact h1.symm
  rw [he]
  exact (LinearEquiv.coe_det _).symm.trans (congrArg Units.val (P.isotropyEquiv_det κ))

/-- The isotropy action on the horizontal space as a linear isometric equivalence. -/
def horizAd (k₀ : P.group.G) (hk : P.sigma k₀ = k₀) : Horiz P ≃ₗᵢ[ℝ] Horiz P :=
  ((horizAdₗ P k₀).isometryOfInner (horizAdₗ_inner P k₀ hk)).toLinearIsometryEquiv rfl

theorem horizAd_apply (k₀ : P.group.G) (hk : P.sigma k₀ = k₀) (v : Horiz P) :
    horizAd P k₀ hk v = horizAdₗ P k₀ v := rfl

/-- Pullbacks of isotropy-invariant alternating maps on the horizontal space are descending. -/
theorem isDescending_comp_horizProj {k : ℕ} (α : Horiz P [⋀^Fin k]→L[ℝ] ℝ)
    (hα : ∀ (k₀ : P.group.G) (_ : P.sigma k₀ = k₀) (v : Fin k → Horiz P),
      α (fun i => horizAdₗ P k₀ (v i)) = α v) :
    IsDescending P (α.compContinuousLinearMap (horizProj P)) := by
  constructor
  · intro a a' h
    exact congrArg α (funext fun i => horizProjₗ_eq_of_sub_mem P (h i))
  · intro k₀ hk a
    exact (congrArg α (funext fun i => horizProjₗ_adMap P k₀ hk (a i))).trans (hα k₀ hk _)

end Horizontal

/-! ### Nowhere vanishing and duality -/

section Duality
open scoped RealInnerProductSpace

/-- A nonzero descending alternating map gives a nowhere vanishing form on `X`. -/
theorem descended_ne_zero {k : ℕ} {δ : P.group.E [⋀^Fin k]→L[ℝ] ℝ} (hδ : IsDescending P δ)
    (h0 : δ ≠ 0) (x : X.M) : descended P δ x ≠ 0 := by
  intro h
  apply h0
  ext a
  obtain ⟨g, rfl⟩ := P.onto x
  have h1 := DFunLike.congr_fun (congrFun (mpullback_descended P hδ) g)
    (fun i => leftT P g (a i))
  rw [mpullback_apply, h] at h1
  have h2 : leftInvariantForm P.group δ g (fun i => leftT P g (a i)) =
      δ (fun i => toIdentity P g (leftT P g (a i))) := rfl
  rw [h2] at h1
  simp only [toIdentity_left] at h1
  exact h1.symm

/-- **Duality for invariant forms**: a nonzero descending alternating map of degree `m` has a
descending complement of degree `dim X - m` such that the wedge of the descended forms vanishes
nowhere. The complement is the Hodge star on the horizontal space. -/
theorem exists_dual_descending {m : ℕ} {β : P.group.E [⋀^Fin m]→L[ℝ] ℝ} (hβ : IsDescending P β)
    (h0 : β ≠ 0) :
    ∃ (j : ℕ) (γ : P.group.E [⋀^Fin j]→L[ℝ] ℝ) (hγ : IsDescending P γ),
      m + j = Module.finrank ℝ X.E ∧
      ∀ x : X.M, (SmoothForm.wedge
        (⟨descended P β, (descended_smooth P hβ).mem_smoothBundleForms⟩ :
          SmoothForm (model X.E) X.M ℝ m)
        (⟨descended P γ, (descended_smooth P hγ).mem_smoothBundleForms⟩ :
          SmoothForm (model X.E) X.M ℝ j)).1 x ≠ 0 := by
  let n := finrank ℝ (Horiz P)
  have : Fact (finrank ℝ (Horiz P) = n) := ⟨rfl⟩
  let βh : Horiz P [⋀^Fin m]→L[ℝ] ℝ := β.compContinuousLinearMap (horizIncl P)
  have hfac : β = βh.compContinuousLinearMap (horizProj P) := hβ.eq_comp_horizProj P
  have hβh : βh ≠ 0 := by
    intro h
    apply h0
    rw [hfac, h]
    rfl
  have hmn : m ≤ n := by
    by_contra hlt
    apply hβh
    ext v
    refine βh.toAlternatingMap.map_linearDependent v fun hli => hlt ?_
    simpa using hli.fintype_card_le_finrank
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hmn
  have hkl : m + j = finrank ℝ (Horiz P) := hj.symm
  let o : Orientation ℝ (Horiz P) (Fin n) := (stdOrthonormalBasis ℝ (Horiz P)).toBasis.orientation
  let γh : Horiz P [⋀^Fin j]→L[ℝ] ℝ := o.formHodgeStar hkl βh
  have hinvβ (k₀ : P.group.G) (hk : P.sigma k₀ = k₀) (v : Fin m → Horiz P) :
      βh (fun i => horizAdₗ P k₀ (v i)) = βh v :=
    (congrArg β (funext fun i => horizInclₗ_adₗ P k₀ hk (v i))).trans
      (hβ.isotropy k₀ hk fun i => horizInclₗ P (v i))
  have hinvγ (k₀ : P.group.G) (hk : P.sigma k₀ = k₀) (v : Fin j → Horiz P) :
      γh (fun i => horizAdₗ P k₀ (v i)) = γh v := by
    have hor : Orientation.map (Fin n) (horizAd P k₀ hk).toLinearEquiv o = o := by
      rw [Orientation.map_eq_iff_det_pos _ _ (by simp [n])]
      have hd : LinearMap.det ((horizAd P k₀ hk).toLinearEquiv : Horiz P →ₗ[ℝ] Horiz P) =
          LinearMap.det (horizAdₗ P k₀) := congrArg _ (LinearMap.ext fun _ => rfl)
      rw [hd, horizAdₗ_det P k₀ hk]
      exact one_pos
    have h1 := formHodgeStar_comp_isometry o (horizAd P k₀ hk) hor hkl βh
    have h2 : βh.compContinuousLinearMap
        (horizAd P k₀ hk).toLinearIsometry.toContinuousLinearMap = βh := by
      ext w
      exact hinvβ k₀ hk w
    rw [h2] at h1
    exact DFunLike.congr_fun h1 v
  let γ : P.group.E [⋀^Fin j]→L[ℝ] ℝ := γh.compContinuousLinearMap (horizProj P)
  have hγ : IsDescending P γ := isDescending_comp_horizProj P γh hinvγ
  have hwedge : β.wedge γ = (βh.wedge γh).compContinuousLinearMap (horizProj P) := by
    rw [← wedge_compContinuousLinearMap, ← hfac]
  have hne : β.wedge γ ≠ 0 := by
    intro h
    let b := stdOrthonormalBasis ℝ (Horiz P)
    have h1 := DFunLike.congr_fun (hwedge.symm.trans h)
      (fun i => horizIncl P (b (finCongr hkl i)))
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      o.wedge_formHodgeStar_apply hkl βh βh] at h1
    have h3 : ((⇑(horizProj P) ∘ fun i => (horizIncl P) (b (finCongr hkl i))) ∘
        ⇑(finCongr (hkl.trans (Fact.out)).symm)) = b := by
      funext i
      simp [horizProj_incl]
    rw [h3] at h1
    have h1 : alternatingFormInner (Horiz P) m βh βh * o.volumeForm b = 0 := h1
    have h4 : |o.volumeForm b| = 1 := o.abs_volumeForm_apply_of_orthonormal b
    have h5 : alternatingFormInner (Horiz P) m βh βh ≠ 0 :=
      fun h => hβh (alternatingFormInner_self_eq_zero.mp h)
    rcases mul_eq_zero.mp h1 with h6 | h6
    · exact h5 h6
    · rw [h6] at h4
      simp at h4
  refine ⟨j, γ, hγ, hkl.trans (finrank_horiz P), fun x => ?_⟩
  rw [descended_wedge P hβ hγ]
  exact descended_ne_zero P (hβ.wedge P hγ) hne x

end Duality

end CartanDetection
