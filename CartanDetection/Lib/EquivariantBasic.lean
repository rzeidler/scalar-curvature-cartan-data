module
public import CartanDetection.Lib.ScalarTrace
public import CartanDetection.Lib.TorusProjection
public import CartanDetection.Lib.MaurerCartan
public import CartanDetection.Lib.FlagDescent

/-! Equivariant-basic forms for `G → G/T_K`: `End(W)`-valued forms on `G` which are horizontal
and transform under right translation by `s ∈ T_K` by conjugation with `W(ŝ)`, for a module `W`
of the spin cover. They form a subring of the form algebra, closed under real scalars, and their
traces descend to the flag manifold. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X) (W : UnitaryRep (spinCover P).H)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "EndW" => W.V →L[ℂ] W.V

/-! ### Lifts and conjugation -/

/-- Every element of `T_K` lifts to the spin cover. -/
theorem exists_lift (s : TK P) : ∃ sh : (spinCover P).H.G, (spinCover P).q sh = (s : P.group.G) :=
  ((spinCover P).image (s : P.group.G)).mpr (isotropyTorus_fixed P s)

theorem act_mul_act_inv (sh : (spinCover P).H.G) : W.act sh * W.act sh⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem act_inv_mul_act (sh : (spinCover P).H.G) : W.act sh⁻¹ * W.act sh = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

/-- Conjugation by `W(ŝ)` as a real-linear map. -/
def conjW (sh : (spinCover P).H.G) : EndW →L[ℝ] EndW := conjL P W (W.act sh) (W.act sh⁻¹)

theorem conjW_apply (sh : (spinCover P).H.G) (x : EndW) :
    conjW P W sh x = W.act sh * x * W.act sh⁻¹ :=
  (mul_assoc _ _ _).symm

theorem conjW_mul (sh : (spinCover P).H.G) (x y : EndW) :
    conjW P W sh x * conjW P W sh y = conjW P W sh (x * y) := by
  rw [conjW_apply, conjW_apply, conjW_apply]
  calc W.act sh * x * W.act sh⁻¹ * (W.act sh * y * W.act sh⁻¹)
      = W.act sh * x * (W.act sh⁻¹ * W.act sh) * y * W.act sh⁻¹ := by noncomm_ring
    _ = W.act sh * (x * y) * W.act sh⁻¹ := by rw [act_inv_mul_act]; noncomm_ring

theorem conjW_one (sh : (spinCover P).H.G) : conjW P W sh 1 = 1 := by
  rw [conjW_apply, mul_one, act_mul_act_inv]

theorem trC_conjW (sh : (spinCover P).H.G) (x : EndW) : trC (conjW P W sh x) = trC x := by
  rw [conjW_apply, trC_mul_comm, ← mul_assoc, act_inv_mul_act, one_mul]

/-! ### Equivariant-basic forms -/

/-- An `End(W)`-valued form on `G` is *equivariant-basic* for `G → G/T_K`. -/
def IsEB {k : ℕ} (φ : SmoothForm IG P.group.G EndW k) : Prop :=
  ∀ (g : P.group.G) (s : TK P) (sh : (spinCover P).H.G),
    (spinCover P).q sh = (s : P.group.G) →
    ∀ (v : Fin k → TangentSpace IG g) (w : Fin k → TangentSpace IG (g * (s : P.group.G))),
      (∀ i, toIdentity P g (v i) - adMap P s (toIdentity P (g * s) (w i)) ∈ torusLie P) →
        φ.1 g v = W.act sh * φ.1 (g * s) w * W.act sh⁻¹

variable {P W}

theorem IsEB.zero {k : ℕ} : IsEB P W (0 : SmoothForm IG P.group.G EndW k) := by
  intro g s sh _ v w _
  change (0 : EndW) = W.act sh * (0 : EndW) * W.act sh⁻¹
  rw [mul_zero, zero_mul]

theorem IsEB.add {k : ℕ} {φ ψ : SmoothForm IG P.group.G EndW k} (hφ : IsEB P W φ)
    (hψ : IsEB P W ψ) : IsEB P W (φ + ψ) := by
  intro g s sh hs v w hvw
  change φ.1 g v + ψ.1 g v = W.act sh * (φ.1 (g * s) w + ψ.1 (g * s) w) * W.act sh⁻¹
  rw [hφ g s sh hs v w hvw, hψ g s sh hs v w hvw, mul_add, add_mul]

theorem IsEB.neg {k : ℕ} {φ : SmoothForm IG P.group.G EndW k} (hφ : IsEB P W φ) :
    IsEB P W (-φ) := by
  intro g s sh hs v w hvw
  change -(φ.1 g v) = W.act sh * (-(φ.1 (g * s) w)) * W.act sh⁻¹
  rw [hφ g s sh hs v w hvw, mul_neg, neg_mul]

theorem IsEB.smul {k : ℕ} {φ : SmoothForm IG P.group.G EndW k} (hφ : IsEB P W φ) (r : ℝ) :
    IsEB P W (r • φ) := by
  intro g s sh hs v w hvw
  change r • φ.1 g v = W.act sh * (r • φ.1 (g * s) w) * W.act sh⁻¹
  rw [hφ g s sh hs v w hvw, ← conjW_apply, ← conjW_apply, map_smul]

theorem IsEB.one : IsEB P W (oneForm : SmoothForm IG P.group.G EndW 0) := by
  intro g s sh _ v w _
  rw [oneForm_apply, oneForm_apply, mul_one, act_mul_act_inv]

/-- The wedge product of equivariant-basic forms is equivariant-basic. -/
theorem IsEB.wedge {k l : ℕ} {φ : SmoothForm IG P.group.G EndW k}
    {ψ : SmoothForm IG P.group.G EndW l} (hφ : IsEB P W φ) (hψ : IsEB P W ψ) :
    IsEB P W (SmoothForm.wedgeWith mulR φ ψ) := by
  intro g s sh hs v w hvw
  rw [← conjW_apply, SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  congr 1
  have h1 := hφ g s sh hs (fun i => v (σ (Fin.castAdd l i))) (fun i => w (σ (Fin.castAdd l i)))
    fun i => hvw _
  have h2 := hψ g s sh hs (fun j => v (σ (Fin.natAdd k j))) (fun j => w (σ (Fin.natAdd k j)))
    fun j => hvw _
  rw [← conjW_apply] at h1 h2
  exact (congrArg₂ (fun a b : EndW => a * b) h1 h2).trans (conjW_mul P W sh _ _)

variable (P W)

/-! ### The subring -/

/-- The additive subgroup of elements with equivariant-basic components. -/
def ebAddSubgroup : AddSubgroup (FormAlg IG P.group.G W.V) where
  carrier := {a | ∀ k, IsEB P W (a k)}
  zero_mem' := fun _ => IsEB.zero
  add_mem' := fun {_ _} ha hb k => (ha k).add (hb k)
  neg_mem' := fun {_} ha k => (ha k).neg

variable {P W}

theorem hom_mem_ebAddSubgroup {k : ℕ} {φ : SmoothForm IG P.group.G EndW k} (hφ : IsEB P W φ) :
    hom k φ ∈ ebAddSubgroup P W := by
  classical
  intro j
  by_cases h : k = j
  · subst h
    exact (DirectSum.of_eq_same (β := EndForms IG P.group.G W.V) k φ).symm ▸ hφ
  · exact (DirectSum.of_eq_of_ne (β := EndForms IG P.group.G W.V) k j φ fun e => h e.symm).symm ▸
      IsEB.zero

theorem hom_mul_mem_ebAddSubgroup {k : ℕ} {φ : SmoothForm IG P.group.G EndW k}
    (hφ : IsEB P W φ) {b : FormAlg IG P.group.G W.V} (hb : b ∈ ebAddSubgroup P W) :
    hom k φ * b ∈ ebAddSubgroup P W := by
  classical
  rw [← DirectSum.sum_support_of b, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun l _ => ?_
  exact (hom_mul_hom φ (b l)) ▸ hom_mem_ebAddSubgroup (hφ.wedge (hb l))

theorem mul_mem_ebAddSubgroup {a b : FormAlg IG P.group.G W.V} (ha : a ∈ ebAddSubgroup P W)
    (hb : b ∈ ebAddSubgroup P W) : a * b ∈ ebAddSubgroup P W := by
  classical
  rw [← DirectSum.sum_support_of a, Finset.sum_mul]
  exact AddSubgroup.sum_mem _ fun k _ => hom_mul_mem_ebAddSubgroup (ha k) hb

variable (P W)

/-- The subring of the form algebra of elements with equivariant-basic components. -/
def ebSubring : Subring (FormAlg IG P.group.G W.V) where
  carrier := {a | ∀ k, IsEB P W (a k)}
  zero_mem' := (ebAddSubgroup P W).zero_mem
  add_mem' := fun {_ _} ha hb => (ebAddSubgroup P W).add_mem ha hb
  neg_mem' := fun {_} ha => (ebAddSubgroup P W).neg_mem ha
  one_mem' := hom_mem_ebAddSubgroup (k := 0) IsEB.one
  mul_mem' := fun {_ _} ha hb => mul_mem_ebAddSubgroup ha hb

variable {P W}

theorem mem_ebSubring_iff {a : FormAlg IG P.group.G W.V} :
    a ∈ ebSubring P W ↔ ∀ k, IsEB P W (a k) := Iff.rfl

theorem hom_mem_ebSubring {k : ℕ} {φ : SmoothForm IG P.group.G EndW k} (hφ : IsEB P W φ) :
    hom k φ ∈ ebSubring P W :=
  hom_mem_ebAddSubgroup hφ

theorem smul_mem_ebSubring (r : ℝ) {a : FormAlg IG P.group.G W.V} (ha : a ∈ ebSubring P W) :
    r • a ∈ ebSubring P W :=
  fun k => (ha k).smul r

variable (P W) in
/-- The subring of equivariant-basic forms is divisible. -/
theorem ebSubring_div : ∀ n : ℕ, 0 < n → ∀ b ∈ ebSubring P W, ∃ c ∈ ebSubring P W,
    (n : FormAlg IG P.group.G W.V) * c = b := by
  intro n hn b hb
  refine ⟨(n : ℝ)⁻¹ • b, smul_mem_ebSubring _ hb, ?_⟩
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-! ### Left-invariant forms -/

/-- Pointwise criterion: a form given in left-invariant coordinates by an alternating map which
is horizontal and `Ad(T_K)`-equivariant is equivariant-basic. -/
theorem isEB_of_apply {k : ℕ} (φ : SmoothForm IG P.group.G EndW k)
    (β : P.group.E [⋀^Fin k]→L[ℝ] EndW)
    (hφ : ∀ (g : P.group.G) (v : Fin k → TangentSpace IG g),
      φ.1 g v = β (fun i => toIdentity P g (v i)))
    (h0 : ∀ a a' : Fin k → P.group.E, (∀ i, a i - a' i ∈ torusLie P) → β a = β a')
    (hAd : ∀ (s : TK P) (sh : (spinCover P).H.G), (spinCover P).q sh = (s : P.group.G) →
      ∀ a : Fin k → P.group.E,
        β (fun i => adMap P s (a i)) = W.act sh * β a * W.act sh⁻¹) :
    IsEB P W φ := by
  intro g s sh hs v w hvw
  rw [hφ, hφ, h0 _ _ hvw]
  exact hAd s sh hs _

/-- A left-invariant form with horizontal `Ad(T_K)`-equivariant value at the identity is
equivariant-basic. -/
theorem leftInvariantForm_isEB {k : ℕ} (β : P.group.E [⋀^Fin k]→L[ℝ] EndW)
    (h0 : ∀ a a' : Fin k → P.group.E, (∀ i, a i - a' i ∈ torusLie P) → β a = β a')
    (hAd : ∀ (s : TK P) (sh : (spinCover P).H.G), (spinCover P).q sh = (s : P.group.G) →
      ∀ a : Fin k → P.group.E,
        β (fun i => adMap P s (a i)) = W.act sh * β a * W.act sh⁻¹) :
    IsEB P W (⟨leftInvariantForm P.group β,
      (leftInvariantForm_smooth _ _).mem_smoothBundleForms⟩ : SmoothForm IG P.group.G EndW k) :=
  isEB_of_apply _ β (fun _ _ => rfl) h0 hAd

theorem leftOneForm_isEB (L : P.group.E →L[ℝ] EndW) (h0 : ∀ u ∈ torusLie P, L u = 0)
    (hAd : ∀ (s : TK P) (sh : (spinCover P).H.G), (spinCover P).q sh = (s : P.group.G) →
      ∀ x, L (adMap P s x) = W.act sh * L x * W.act sh⁻¹) :
    IsEB P W (leftOneForm P.group L) :=
  leftInvariantForm_isEB (ContinuousAlternatingMap.ofSubsingleton ℝ P.group.E EndW (0 : Fin 1) L)
    (fun a a' h => by
      change L (a 0) = L (a' 0)
      have := h0 _ (h 0)
      rwa [map_sub, sub_eq_zero] at this)
    (fun s sh hs a => hAd s sh hs (a 0))

variable (P W) in
/-- `Ad`-equivariance of the module differential along `𝔨`. -/
theorem repD_coverInverse_adMap (s : TK P) (sh : (spinCover P).H.G)
    (hs : (spinCover P).q sh = (s : P.group.G)) (x : P.group.E) (hx : x ∈ sigmaEigenspace P 1) :
    repD W (coverInverse P (adMap P s x)) =
      W.act sh * repD W (coverInverse P x) * W.act sh⁻¹ := by
  rw [← range_coverD] at hx
  obtain ⟨w, rfl⟩ := hx
  change repD W (coverInverse P (adMap P s (coverD P w))) =
    W.act sh * repD W (coverInverse P (coverD P w)) * W.act sh⁻¹
  rw [adMap_eq, ← hs, ← coverD_adG, coverInverse_coverD, coverInverse_coverD, repD_adG]

/-! ### Traces descend to the flag manifold -/

/-- The trace of an equivariant-basic form, as a scalar form on `G`. -/
def trForm {k : ℕ} (φ : SmoothForm IG P.group.G EndW k) :
    SmoothForm IG P.group.G (ℂ →L[ℂ] ℂ) k :=
  SmoothForm.mapCoeff cplxEnd (SmoothForm.mapCoeff trC φ)

theorem trForm_isBasic {k : ℕ} {φ : SmoothForm IG P.group.G EndW k} (hφ : IsEB P W φ) :
    RoughForm.IsBasic (I := IG) IF (QuotientGroup.mk : P.group.G → Flag P) (trForm φ).1 := by
  refine isBasic_mk P _ fun g s v w hvw => ?_
  obtain ⟨sh, hs⟩ := exists_lift P s
  change (SmoothForm.mapCoeff cplxEnd (SmoothForm.mapCoeff trC φ)).1 g v =
    (SmoothForm.mapCoeff cplxEnd (SmoothForm.mapCoeff trC φ)).1 (g * s) w
  rw [mapCoeff_apply', mapCoeff_apply', mapCoeff_apply', mapCoeff_apply', hφ g s sh hs v w hvw,
    ← conjW_apply, trC_conjW]

/-- The descended trace on the flag manifold. -/
def trFlag {k : ℕ} {φ : SmoothForm IG P.group.G EndW k} (hφ : IsEB P W φ) :
    SmoothForm IF (Flag P) (ℂ →L[ℂ] ℂ) k :=
  SmoothForm.descendedForm (quotient_submersion P) QuotientGroup.mk_surjective
    (trForm φ) (trForm_isBasic hφ)

theorem pull_trFlag {k : ℕ} {φ : SmoothForm IG P.group.G EndW k} (hφ : IsEB P W φ) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (hom k (trFlag hφ)) =
      trS (hom k φ) :=
  ((pullAlg_hom _ _ k _).trans
    (congrArg (hom k) (SmoothForm.mpullback_descendedForm))).trans (trS_hom k φ).symm

/-- The trace of an equivariant-basic element is pulled back from the flag manifold. -/
theorem exists_flag_trS {a : FormAlg IG P.group.G W.V} (ha : a ∈ ebSubring P W) :
    ∃ c : FormAlg (model (FlagManifold.E P)) (Flag P) ℂ,
      pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) c = trS a := by
  classical
  refine ⟨∑ k ∈ a.support, hom k (trFlag (ha k)), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← DirectSum.sum_support_of a, map_sum]
  exact Finset.sum_congr rfl fun k _ => pull_trFlag (ha k)

end CartanDetection
