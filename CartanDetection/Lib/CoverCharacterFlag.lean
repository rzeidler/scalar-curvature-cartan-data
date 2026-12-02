module
public import CartanDetection.Lib.CoverConnections
public import CartanDetection.Lib.EquivariantBasic
public import CartanDetection.Lib.AlgebraicTransgression
public import CartanDetection.Lib.FlagChern
public import CartanDetection.Lib.TopIntegral
public import CartanDetection.Lib.TwistedPullback
public import CartanDetection.Lib.ProductFormula
public import CartanDetection.Lib.WeightInvariance

/-! The Chern–Weil character of the canonical connection of `G → X`, pulled back to the flag
manifold `G/T_K`, is the Chern character of the torus weights:
`π^* ch(W) = [Σ_ν exp(i/2π · F_ν)]` in the de Rham algebra of `G/T_K`.

The canonical connection `W_*(pr_𝔨 θ)` and the torus connection `W_*(pr_𝔱 θ)` on `G × W` differ
by an equivariant-basic one-form for `G → G/T_K`, so the algebraic Chern–Simons transgression
between them has an equivariant-basic primitive whose trace descends to `G/T_K`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-! ### Components, real parts and traces in the form rings -/

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']

/-- An additive map of form rings which is given degreewise on homogeneous elements is given
degreewise on components. -/
theorem apply_of_hom (Φ : FormAlg I M V →+ FormAlg I M V')
    (L : ∀ j, SmoothForm I M (V →L[ℂ] V) j →ₗ[ℝ] SmoothForm I M (V' →L[ℂ] V') j)
    (h : ∀ j φ, Φ (hom j φ) = hom j (L j φ)) (z : FormAlg I M V) (n : ℕ) :
    (Φ z) n = L n (z n) := by
  classical
  induction z using DirectSum.induction_on with
  | zero =>
    rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply]
    exact (LinearMap.map_zero (L n)).symm
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ha, hb]
    exact (LinearMap.map_add (L n) _ _).symm
  | of j φ =>
    refine (congrArg (fun a : FormAlg I M V' => a n) (h j φ)).trans ?_
    by_cases hj : j = n
    · subst hj
      exact (DirectSum.of_eq_same (β := EndForms I M V') j _).trans
        (congrArg _ (DirectSum.of_eq_same (β := EndForms I M V) j φ).symm)
    · have h' : n ≠ j := fun e => hj e.symm
      exact (DirectSum.of_eq_of_ne (β := EndForms I M V') j n _ h').trans (by
        rw [show (hom j φ) n = 0 from DirectSum.of_eq_of_ne (β := EndForms I M V) j n φ h']
        exact (LinearMap.map_zero (L n)).symm)

/-- The scalar trace commutes with the exterior derivative. -/
theorem trS_dAlg (a : FormAlg I M V) : trS (dAlg a) = dAlg (trS a) := by
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | of k φ =>
    exact ((congrArg trS (dAlg_hom k φ)).trans (trS_hom _ _)).trans
      (((congrArg dAlg (trS_hom k φ)).trans (dAlg_hom _ _)).trans
        (congrArg (hom (k + 1)) ((SmoothForm.mextDerivₗ_mapCoeff _ _).trans
          (congrArg _ (SmoothForm.mextDerivₗ_mapCoeff _ _))))).symm

/-- The components of the scalar trace. -/
theorem trS_apply (a : FormAlg I M V) (n : ℕ) :
    (trS a) n = SmoothForm.mapCoeff cplxEnd (SmoothForm.mapCoeff trC (a n)) :=
  apply_of_hom trS
    (fun j => (SmoothForm.mapCoeff (I := I) (M := M) (k := j) cplxEnd).comp
      (SmoothForm.mapCoeff (I := I) (M := M) (k := j) (trC (V := V))))
    (fun j φ => trS_hom j φ) a n

theorem cst_mul_hom (c : ℂ) (j : ℕ) (φ : SmoothForm I M (ℂ →L[ℂ] ℂ) j) :
    cst I M c * hom j φ = hom j (SmoothForm.mapCoeff (mulRight (cplxEnd c)) φ) :=
  (Subring.mem_center_iff.mp (cst_mem_center c) (hom j φ)).symm.trans
    (hom_mul_constElt j φ (cplxEnd c))

/-- The components of a constant multiple. -/
theorem cst_mul_apply (c : ℂ) (z : FormAlg I M ℂ) (n : ℕ) :
    (cst I M c * z) n = SmoothForm.mapCoeff (mulRight (cplxEnd c)) (z n) :=
  apply_of_hom (AddMonoidHom.mulLeft (cst I M c))
    (fun j => SmoothForm.mapCoeff (I := I) (M := M) (k := j) (mulRight (cplxEnd c)))
    (fun j φ => cst_mul_hom c j φ) z n

theorem pullAlg_cst (f : M' → M) (hf : ContMDiff I' I ∞ f) (c : ℂ) :
    pullAlg f hf (cst I M c) = cst I' M' c :=
  (pullAlg_gaugeElt _ _ _).trans (gaugeElt_congr fun _ => rfl)

theorem reC_mulRight_cplxEnd_trC (c : ℂ) (A : V →L[ℂ] V) :
    reC (mulRight (cplxEnd c) (cplxEnd (trC A))) = reTrace c A := by
  rw [reC_apply]
  change (cplxEnd (trC A) (cplxEnd c 1)).re = (c • trC A).re
  rw [cplxEnd_apply]
  change (trC A • c).re = (c • trC A).re
  rw [smul_eq_mul, smul_eq_mul, mul_comm]

/-- The real part of the degree `n` component of `c · z`. -/
def rePart (c : ℂ) (n : ℕ) (z : FormAlg I M ℂ) : SmoothForm I M ℝ n :=
  SmoothForm.mapCoeff reC ((cst I M c * z) n)

theorem rePart_add (c : ℂ) (n : ℕ) (z z' : FormAlg I M ℂ) :
    rePart c n (z + z') = rePart c n z + rePart c n z' :=
  (congrArg (SmoothForm.mapCoeff reC)
    ((congrArg (fun a : FormAlg I M ℂ => a n) (mul_add (cst I M c) z z')).trans
      (DirectSum.add_apply _ _ n))).trans
    (LinearMap.map_add (SmoothForm.mapCoeff (I := I) (M := M) (k := n) reC) _ _)

theorem rePart_pullAlg (f : M' → M) (hf : ContMDiff I' I ∞ f) (c : ℂ) (n : ℕ)
    (z : FormAlg I M ℂ) :
    rePart c n (pullAlg f hf z) = SmoothForm.mpullback f hf (rePart c n z) :=
  (congrArg (SmoothForm.mapCoeff reC)
    ((congrArg (fun a : FormAlg I' M' ℂ => a n)
      (((congrArg (fun a => a * pullAlg f hf z) (pullAlg_cst f hf c)).symm.trans
        (map_mul (pullAlg f hf) (cst I M c) z).symm))).trans
      (pullAlg_apply f hf (cst I M c * z) n))).trans
    (SmoothForm.mpullback_mapCoeff reC f hf _).symm

theorem mapCoeff_reC_mulRight_trC (c : ℂ) {n : ℕ} (φ : SmoothForm I M (V →L[ℂ] V) n) :
    SmoothForm.mapCoeff reC (SmoothForm.mapCoeff (mulRight (cplxEnd c))
      (SmoothForm.mapCoeff cplxEnd (SmoothForm.mapCoeff trC φ))) =
      SmoothForm.mapCoeff (reTrace c) φ := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', mapCoeff_apply', mapCoeff_apply', mapCoeff_apply', mapCoeff_apply']
  exact reC_mulRight_cplxEnd_trC c _

/-- The real part of a multiple of the scalar trace is the real trace form. -/
theorem rePart_trS (c : ℂ) (n : ℕ) (a : FormAlg I M V) :
    rePart c n (trS a) = SmoothForm.mapCoeff (reTrace c) (a n) :=
  (congrArg (SmoothForm.mapCoeff reC)
    ((cst_mul_apply c (trS a) n).trans (congrArg _ (trS_apply a n)))).trans
    (mapCoeff_reC_mulRight_trC c (a n))

theorem cst_mul_dAlg (c : ℂ) (z : FormAlg I M ℂ) :
    cst I M c * dAlg z = dAlg (cst I M c * z) := by
  rw [isGradedDerivation.leibniz, dAlg_cst, zero_mul, zero_add]
  exact congrArg (fun a => a * dAlg z) (eps_gaugeElt _).symm

/-- The real parts of the components of an exact element are exact. -/
theorem rePart_dAlg_mem_exactForms (c : ℂ) (n : ℕ) (z : FormAlg I M ℂ) :
    rePart c n (dAlg z) ∈ exactForms I M n := by
  have h : rePart c n (dAlg z) = SmoothForm.mapCoeff reC ((dAlg (cst I M c * z)) n) :=
    congrArg (SmoothForm.mapCoeff reC)
      (congrArg (fun a : FormAlg I M ℂ => a n) (cst_mul_dAlg c z))
  rw [h]
  cases n with
  | zero =>
    rw [dAlg_apply_zero]
    exact (LinearMap.map_zero (SmoothForm.mapCoeff (I := I) (M := M) (k := 0) reC)).symm ▸
      (exactForms I M 0).zero_mem
  | succ n =>
    rw [dAlg_apply_succ, exactForms_succ]
    exact ⟨SmoothForm.mapCoeff reC ((cst I M c * z) n),
      SmoothForm.mextDerivₗ_mapCoeff reC _⟩

/-- Closed forms differing by an exact form have the same class. -/
theorem closedClass_eq_of_sub_mem_exactForms {n : ℕ} {φ ψ : SmoothForm I M ℝ n}
    (hφ : φ ∈ closedForms I M n) (hψ : ψ ∈ closedForms I M n)
    (h : φ - ψ ∈ exactForms I M n) : closedClass φ = closedClass ψ := by
  rw [closedClass_of_mem hφ, closedClass_of_mem hψ, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff]
  exact h

variable [FiniteDimensional ℝ E]

/-- The class of the real part of a homogeneous real closed element. -/
theorem reCl_of_isHom {n : ℕ} {z : FormAlg I M ℂ} (hz : z ∈ realClosed) (h : IsHom n z) :
    reCl z = DirectSum.of (deRhamCohomology I M) n
      (closedClass (SmoothForm.mapCoeff reC (z n))) := by
  classical
  have e : z = cx n (SmoothForm.mapCoeff reC (z n)) := by
    obtain ⟨φ, hφ⟩ := h
    have h1 : hom n (z n) = z := by
      rw [hφ]
      exact congrArg (hom n) (DirectSum.of_eq_same (β := EndForms I M ℂ) n φ)
    exact h1.symm.trans (cx_reC_component hz.1 n).symm
  exact (congrArg reCl e).trans (reCl_cx (reC_component_closed hz.2 n))

omit [FiniteDimensional ℝ E] in
theorem closedClass_eq_of_eq_add {n : ℕ} {φ ψ χ : SmoothForm I M ℝ n}
    (hφ : φ ∈ closedForms I M n) (hψ : ψ ∈ closedForms I M n) (h : φ = ψ + χ)
    (hχ : χ ∈ exactForms I M n) : closedClass φ = closedClass ψ :=
  closedClass_eq_of_sub_mem_exactForms hφ hψ (by rw [h, add_sub_cancel_left]; exact hχ)

omit [FiniteDimensional ℝ E] in
theorem mpullback_mem_closedForms (f : M' → M) (hf : ContMDiff I' I ∞ f) {n : ℕ}
    {φ : SmoothForm I M ℝ n} (h : φ ∈ closedForms I M n) :
    SmoothForm.mpullback f hf φ ∈ closedForms I' M' n := by
  have h1 := (closedForms.mpullback f hf n ⟨φ, h⟩).2
  rwa [closedForms.coe_mpullback] at h1

omit [FiniteDimensional ℝ E] in
theorem coe_mpullback_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {f g : M' → M} (h : f = g) (hf : ContMDiff I' I ∞ f) (φ : SmoothForm I M F n) :
    (SmoothForm.mpullback f hf φ).1 = TauCeti.mpullback (F := F) I' I g φ.1 := by
  subst h
  exact SmoothForm.coe_mpullback f hf φ

omit [FiniteDimensional ℝ E] in
/-- Pullback of the class of a closed form. -/
theorem pullback_of_closedClass [FiniteDimensional ℝ E'] (f : M' → M)
    (hf : ContMDiff I' I ∞ f) {n : ℕ} {φ : SmoothForm I M ℝ n}
    (h : φ ∈ closedForms I M n) :
    pullback f hf (DirectSum.of (deRhamCohomology I M) n (closedClass φ)) =
      DirectSum.of (deRhamCohomology I' M') n (closedClass (SmoothForm.mpullback f hf φ)) := by
  rw [pullback, DirectSum.lmap_of, closedClass_of_mem h, deRhamCohomology.map_mk,
    closedClass_of_mem (mpullback_mem_closedForms f hf h)]
  exact congrArg _ (congrArg _ (Subtype.ext (closedForms.coe_mpullback f hf n ⟨φ, h⟩)))

omit [FiniteDimensional ℝ E] in
theorem cst_mul_sum_pow_mem_realClosed {ι : Type*} (t : Finset ι) (z : ι → FormAlg I M ℂ)
    (hc : ∀ i, conjAlg (z i) = -z i) (hd : ∀ i, dAlg (z i) = 0)
    (hcen : ∀ i, z i ∈ Subring.center (FormAlg I M ℂ)) (k : ℕ) :
    cst I M (evenCoefficient k) * ∑ i ∈ t, z i ^ k ∈ realClosed (I := I) (M := M) := by
  rw [Finset.mul_sum]
  exact Subring.sum_mem _ fun i _ => evenCoefficient_mul_pow_mem (hc i) (hd i) (hcen i) k

omit [FiniteDimensional ℝ E] in
theorem isHom_cst_mul_sum_pow {ι : Type*} (t : Finset ι) (z : ι → FormAlg I M ℂ)
    (hz : ∀ i, IsHom 2 (z i)) (c : ℂ) (k : ℕ) :
    IsHom (2 * k) (cst I M c * ∑ i ∈ t, z i ^ k) :=
  (IsHom.mul (⟨_, rfl⟩ : IsHom 0 (cst I M c))
    (IsHom.sum _ _ fun i _ => (hz i).pow k)).cast (by omega)

/-- The class of the real part of a sum of real closed elements of even degrees. -/
theorem reCl_sum_even (N : ℕ) (t : ℕ → FormAlg I M ℂ) (hr : ∀ k, t k ∈ realClosed)
    (hh : ∀ k, IsHom (2 * k) (t k)) :
    reCl (∑ k ∈ Finset.range N, t k) =
      ∑ k ∈ Finset.range N, DirectSum.of (deRhamCohomology I M) (2 * k)
        (closedClass (SmoothForm.mapCoeff reC ((t k) (2 * k)))) :=
  (reCl_sum _ _ fun k _ => hr k).trans
    (Finset.sum_congr rfl fun k _ => reCl_of_isHom (hr k) (hh k))

omit [FiniteDimensional ℝ E] in
theorem coe_center_sum {ι : Type*} (t : Finset ι) (f : ι → Subring.center (FormAlg I M ℂ)) :
    ((∑ i ∈ t, f i : Subring.center (FormAlg I M ℂ)) : FormAlg I M ℂ) =
      ∑ i ∈ t, (f i : FormAlg I M ℂ) :=
  map_sum (Subring.subtype (Subring.center (FormAlg I M ℂ))) f t

section ChernSum
variable {D : Type*} [AddCommGroup D]
attribute [local instance] cenAlgebra
variable (F : D →+ FormAlg I M ℂ) (hF : ∀ μ, IsHom 2 (F μ)) (N : ℕ)
  (hN : finrank ℝ E < N * 2)

/-- The Chern character of a sum of exponentials, by degree. -/
theorem gChHom_sum_single {ι : Type*} (t : Finset ι) (μ : ι → D) :
    ((gChHom F hF N hN (∑ i ∈ t, AddMonoidAlgebra.single (μ i) (1 : ℂ)) :
        Subring.center (FormAlg I M ℂ)) : FormAlg I M ℂ) =
      ∑ k ∈ Finset.range N, cst I M (evenCoefficient k) * ∑ i ∈ t, F (μ i) ^ k := by
  have h1 : ((gChHom F hF N hN (∑ i ∈ t, AddMonoidAlgebra.single (μ i) (1 : ℂ)) :
      Subring.center (FormAlg I M ℂ)) : FormAlg I M ℂ) = ∑ i ∈ t, gCh F N (μ i) := by
    rw [map_sum]
    refine (coe_center_sum _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (gChHom_single F hF N hN _ 1).trans ?_
    rw [map_one, one_mul]
  refine h1.trans ?_
  refine (Finset.sum_comm (s := t) (t := Finset.range N)
    (f := fun i k => cst I M (evenCoefficient k) * F (μ i) ^ k)).trans ?_
  exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm

end ChernSum

theorem sum_range_eq_of_zero {A : Type*} [AddCommMonoid A] (f : ℕ → A) {a b : ℕ}
    (h : ∀ k, a ≤ k → f k = 0) (hab : a ≤ b) :
    ∑ k ∈ Finset.range a, f k = ∑ k ∈ Finset.range b, f k :=
  Finset.sum_subset (Finset.range_subset_range.mpr hab) fun k _ hk =>
    h k (by rw [Finset.mem_range] at hk; omega)

end General

variable {X : SymmetricSpace} (P : Presentation X) (W : UnitaryRep (spinCover P).H)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "IX" => model X.E
local notation "EndW" => W.V →L[ℂ] W.V
local notation "RG" => FormAlg IG P.group.G ℂ
local notation "RF" => FormAlg IF (Flag P) ℂ

attribute [local instance] centerAlgebra cenAlgebra

/-! ### The difference `pr_𝔨 - pr_𝔱` -/

theorem prK_of_mem (u : P.group.E) (hu : u ∈ sigmaEigenspace P 1) : prK P u = u := by
  rw [prK_apply, tangentProjection_fixed P u hu, sub_zero]

theorem prKT_torus (u : P.group.E) (hu : u ∈ torusLie P) : (prK P - prT P) u = 0 := by
  change prK P u - prT P u = 0
  rw [prK_of_mem P u (torusLie_le P hu), prT_of_mem P u hu, sub_self]

theorem prKT_mem (x : P.group.E) : (prK P - prT P) x ∈ sigmaEigenspace P 1 :=
  Submodule.sub_mem _ (prK_mem P x) (torusLie_le P (prT_mem P x))

theorem prK_adMap (s : TK P) (x : P.group.E) :
    prK P (adMap P s x) = adMap P s (prK P x) := by
  rw [prK_eq, prK_eq, adMap_eq, dsigma_adG P _ (isotropyTorus_fixed P s), ← map_add, map_smul]

theorem prKT_adMap (s : TK P) (x : P.group.E) :
    (prK P - prT P) (adMap P s x) = adMap P s ((prK P - prT P) x) := by
  change prK P (adMap P s x) - prT P (adMap P s x) = adMap P s (prK P x - prT P x)
  rw [prK_adMap, prT_adMap, map_sub, adMap_torusLie P s _ (prT_mem P x)]

theorem coverL_adMap (s : TK P) (sh : (spinCover P).H.G)
    (hs : (spinCover P).q sh = (s : P.group.G)) (y : P.group.E)
    (hy : y ∈ sigmaEigenspace P 1) :
    coverL P W (adMap P s y) = W.act sh * coverL P W y * W.act sh⁻¹ :=
  repD_coverInverse_adMap P W s sh hs y hy

theorem coverL_torus_conj (s : TK P) (sh : (spinCover P).H.G)
    (hs : (spinCover P).q sh = (s : P.group.G)) (u : P.group.E) (hu : u ∈ torusLie P) :
    coverL P W u = W.act sh * coverL P W u * W.act sh⁻¹ := by
  have h := coverL_adMap P W s sh hs u (torusLie_le P hu)
  rwa [adMap_torusLie P s u hu] at h

/-- For `u ∈ Lie(T_K)`: `(pr_𝔨 - pr_𝔱)[u, y] = [u, (pr_𝔨 - pr_𝔱) y]`. -/
theorem prKT_bracket_torus (u y : P.group.E) (hu : u ∈ torusLie P) :
    (prK P - prT P) (groupBracket P.group u y) =
      groupBracket P.group u ((prK P - prT P) y) := by
  have h0 : groupBracket P.group (0 : P.group.E) (tangentProjection P y) = 0 := by
    rw [groupBracket_eq_bracketL, map_zero]
    rfl
  have h1 : groupBracket P.group u (prK P y - prT P y) =
      groupBracket P.group u (prK P y) - groupBracket P.group u (prT P y) := by
    simp only [groupBracket_eq_bracketL, map_sub]
  change prK P (groupBracket P.group u y) - prT P (groupBracket P.group u y) =
    groupBracket P.group u (prK P y - prT P y)
  rw [h1, prT_bracket_left P u y hu, prK_bracket, prK_of_mem P u (torusLie_le P hu),
    tangentProjection_fixed P u (torusLie_le P hu), h0,
    torusLie_abelian P u _ hu (prT_mem P y), add_zero, sub_zero]

theorem coverL_prKT_bracket_torus (u y : P.group.E) (hu : u ∈ torusLie P) :
    coverL P W ((prK P - prT P) (groupBracket P.group u y)) =
      coverL P W u * coverL P W ((prK P - prT P) y) -
        coverL P W ((prK P - prT P) y) * coverL P W u := by
  rw [prKT_bracket_torus P u y hu,
    coverL_bracket P W u _ (torusLie_le P hu) (prKT_mem P y)]

/-! ### The three blocks are equivariant-basic -/

/-- The difference of the canonical and the torus connection is equivariant-basic. -/
theorem isEB_connDiff : IsEB P W (connDiff P W) :=
  leftOneForm_isEB (coverL P W ∘L (prK P - prT P))
    (fun u hu => by
      change coverL P W ((prK P - prT P) u) = 0
      rw [prKT_torus P u hu, map_zero])
    (fun s sh hs x => by
      change coverL P W ((prK P - prT P) (adMap P s x)) =
        W.act sh * coverL P W ((prK P - prT P) x) * W.act sh⁻¹
      rw [prKT_adMap]
      exact coverL_adMap P W s sh hs _ (prKT_mem P x))

/-- The curvature of the torus connection is equivariant-basic. -/
theorem isEB_d_connT : IsEB P W (mextDerivₗ IG 1 (connT P W)) := by
  intro g s sh hs v w hvw
  refine (d_connT_apply P W g v).trans ?_
  refine Eq.trans ?_ (congrArg (fun z : EndW => W.act sh * z * W.act sh⁻¹)
    (d_connT_apply P W (g * s) w)).symm
  rw [prT_bracket_adMap P s _ _ _ _ (hvw 0) (hvw 1), mul_neg, neg_mul]
  exact congrArg Neg.neg (coverL_torus_conj P W s sh hs _ (prT_mem P _))

/-- The value of the covariant derivative of the difference of the connections on a pair of
left-translated tangent vectors. -/
def covDiffVal (x y : P.group.E) : EndW :=
  -coverL P W ((prK P - prT P) (groupBracket P.group x y)) +
      (coverL P W (prT P x) * coverL P W ((prK P - prT P) y) -
        coverL P W ((prK P - prT P) y) * coverL P W (prT P x)) -
    (coverL P W (prT P y) * coverL P W ((prK P - prT P) x) -
      coverL P W ((prK P - prT P) x) * coverL P W (prT P y))

theorem covDiffForm_apply_val (g : P.group.G) (v : Fin 2 → TangentSpace IG g) :
    (covDiffForm P W).1 g v = covDiffVal P W (toIdentity P g (v 0)) (toIdentity P g (v 1)) :=
  covDiffForm_apply P W g v

theorem covDiffVal_add_left (x y u : P.group.E) (hu : u ∈ torusLie P) :
    covDiffVal P W (x + u) y = covDiffVal P W x y := by
  have hb : groupBracket P.group (x + u) y =
      groupBracket P.group x y + groupBracket P.group u y := by
    simp only [groupBracket_eq_bracketL, map_add, _root_.add_apply]
  unfold covDiffVal
  simp only [hb, map_add, coverL_prKT_bracket_torus P W u y hu, prT_of_mem P u hu,
    prKT_torus P u hu, add_zero]
  noncomm_ring

theorem covDiffVal_add_right (x y u : P.group.E) (hu : u ∈ torusLie P) :
    covDiffVal P W x (y + u) = covDiffVal P W x y := by
  have hb : groupBracket P.group x (y + u) =
      groupBracket P.group x y + -groupBracket P.group u x := by
    rw [← groupBracket_skew P x u]
    simp only [groupBracket_eq_bracketL, map_add]
  unfold covDiffVal
  simp only [hb, map_add, map_neg, coverL_prKT_bracket_torus P W u x hu, prT_of_mem P u hu,
    prKT_torus P u hu, add_zero]
  noncomm_ring

theorem covDiffVal_adMap (s : TK P) (sh : (spinCover P).H.G)
    (hs : (spinCover P).q sh = (s : P.group.G)) (x y : P.group.E) :
    covDiffVal P W (adMap P s x) (adMap P s y) =
      W.act sh * covDiffVal P W x y * W.act sh⁻¹ := by
  have hb : groupBracket P.group (adMap P s x) (adMap P s y) =
      adMap P s (groupBracket P.group x y) := (adG_bracket P.group s x y).symm
  have e2 : ∀ z, coverL P W (prT P (adMap P s z)) = conjW P W sh (coverL P W (prT P z)) :=
    fun z => by
      rw [prT_adMap, conjW_apply]
      exact coverL_torus_conj P W s sh hs _ (prT_mem P z)
  have e3 : ∀ z, coverL P W ((prK P - prT P) (adMap P s z)) =
      conjW P W sh (coverL P W ((prK P - prT P) z)) := fun z => by
    rw [prKT_adMap, conjW_apply]
    exact coverL_adMap P W s sh hs _ (prKT_mem P z)
  rw [← conjW_apply]
  unfold covDiffVal
  simp only [hb, e2, e3, conjW_mul, map_add, map_sub, map_neg]

/-- The covariant derivative of the difference of the connections is equivariant-basic. -/
theorem isEB_covDiffForm : IsEB P W (covDiffForm P W) := by
  intro g s sh hs v w hvw
  refine (covDiffForm_apply_val P W g v).trans ?_
  refine Eq.trans ?_ (congrArg (fun z : EndW => W.act sh * z * W.act sh⁻¹)
    (covDiffForm_apply_val P W (g * s) w)).symm
  have e0 := (add_sub_cancel (adMap P s (toIdentity P (g * s) (w 0)))
    (toIdentity P g (v 0))).symm
  have e1 := (add_sub_cancel (adMap P s (toIdentity P (g * s) (w 1)))
    (toIdentity P g (v 1))).symm
  exact (congrArg₂ (covDiffVal P W) e0 e1).trans
    ((covDiffVal_add_left P W _ _ _ (hvw 0)).trans
      ((covDiffVal_add_right P W _ _ _ (hvw 1)).trans
        (covDiffVal_adMap P W s sh hs _ _)))

/-! ### The transgression between the two connections -/

set_option maxHeartbeats 1000000 in
/-- **Transgression on `G`.** The traces of the powers of the curvatures of the canonical and
the torus connection differ by the trace of an exact equivariant-basic element. -/
theorem exists_transgression_connK (k : ℕ) :
    ∃ cs ∈ ebSubring P W,
      trS (GradedDifferential.curv dAlg (conn (connK P W)) ^ k) -
          trS (GradedDifferential.curv dAlg (conn (connT P W)) ^ k) = trS (dAlg cs) := by
  have h := GradedDifferential.exists_transgression
    (isGradedDerivation (I := IG) (M := P.group.G) (V := W.V))
    (eps_conn (connT P W)) (eps_conn (connDiff P W))
    (trS (I := IG) (M := P.group.G) (V := W.V))
    (fun a b ha => trS_comm a b ha)
    (fun a b ha hb => (congrArg cS (tr_anticomm a b ha hb)).trans (map_neg cS _))
    (ebSubring P W) (hom_mem_ebSubring (isEB_connDiff P W))
    ((curv_connT_eq_hom P W).symm ▸ hom_mem_ebSubring (isEB_d_connT P W))
    ((covDiff_eq_hom P W).symm ▸ hom_mem_ebSubring (isEB_covDiffForm P W))
    (ebSubring_div P W) k
  rwa [← conn_connK_eq] at h

/-- `Σ_ν F_ν^k` on the flag manifold, over the torus weights `ν` of `W`. -/
def weightPowSum (k : ℕ) : RF := ∑ i, weightCurvFHom P (coverWeights P W i) ^ k

set_option maxHeartbeats 1000000 in
theorem pull_weightPowSum (k : ℕ) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (weightPowSum P W k) =
      trS (GradedDifferential.curv dAlg (conn (connT P W)) ^ k) :=
  ((map_sum (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _ _).trans
    (Finset.sum_congr rfl fun i _ =>
      (map_pow (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _ k).trans
        (congrArg (fun a => a ^ k) (pull_weightCurvFHom P (coverWeights P W i))))).trans
    (trS_curv_connT_pow P W k).symm

set_option maxHeartbeats 1000000 in
/-- **Transgression on `G/T_K`.** The trace of the `k`-th power of the curvature of the canonical
connection is pulled back from the flag manifold, where it is `Σ_ν F_ν^k` up to an exact form. -/
theorem exists_flag_transgression (k : ℕ) :
    ∃ cF : RF, trS (GradedDifferential.curv dAlg (conn (connK P W)) ^ k) =
      pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        (weightPowSum P W k + dAlg cF) := by
  obtain ⟨cs, hcs, h⟩ := exists_transgression_connK P W k
  obtain ⟨cF, hcF⟩ := exists_flag_trS hcs
  refine ⟨cF, ?_⟩
  have h2 : trS (dAlg cs) =
      pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (dAlg cF) :=
    (trS_dAlg cs).trans ((congrArg dAlg hcF.symm).trans (pullAlg_dAlg _ _ cF).symm)
  exact (sub_eq_iff_eq_add'.mp h).trans
    ((congrArg₂ (fun a b => a + b) (pull_weightPowSum P W k).symm h2).trans
      (map_add (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _ _).symm)

/-! ### The Chern–Weil forms on the flag manifold -/

/-- The degree `2k` Chern–Weil form of `W` on `X` as a smooth form. -/
def charSmooth (k : ℕ) : SmoothForm IX X.M ℝ (2 * k) :=
  ⟨characterForm P W k, (characterForm_smooth P W k).mem_smoothBundleForms⟩

theorem charSmooth_closed (k : ℕ) : charSmooth P W k ∈ closedForms IX X.M (2 * k) :=
  characterForm_closed P W k

/-- The degree `2k` Chern–Weil form of `W` pulled back to the flag manifold. -/
def flagCharacterForm (k : ℕ) : SmoothForm IF (Flag P) ℝ (2 * k) :=
  SmoothForm.mpullback (flagToSpace P) (flagToSpace_smooth P) (charSmooth P W k)

theorem flagCharacterForm_closed (k : ℕ) :
    flagCharacterForm P W k ∈ closedForms IF (Flag P) (2 * k) :=
  mpullback_mem_closedForms (flagToSpace P) (flagToSpace_smooth P) (charSmooth_closed P W k)

set_option maxHeartbeats 1000000 in
/-- On `G` the pulled-back Chern–Weil form is the left-invariant form `characterAlt`. -/
theorem pull_flagCharacterForm (k : ℕ) :
    SmoothForm.mpullback (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        (flagCharacterForm P W k) =
      ⟨leftInvariantForm P.group (characterAlt P W k),
        (leftInvariantForm_smooth _ _).mem_smoothBundleForms⟩ :=
  Subtype.ext ((congrArg Subtype.val (SmoothForm.mpullback_mpullback _ _ (mk_smooth P)
    (flagToSpace_smooth P) (charSmooth P W k))).trans
    ((coe_mpullback_congr (funext (flagToSpace_mk P)) _ (charSmooth P W k)).trans
      (mpullback_descended P (characterAlt_descending P W k))))

set_option maxHeartbeats 1000000 in
/-- The pulled-back Chern–Weil form on the flag manifold is the real part of
`(i/2π)^k/k! · Σ_ν F_ν^k` up to the real part of an exact element. -/
theorem flagCharacterForm_eq (k : ℕ) (cF : RF)
    (h : trS (GradedDifferential.curv dAlg (conn (connK P W)) ^ k) =
      pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        (weightPowSum P W k + dAlg cF)) :
    flagCharacterForm P W k = rePart (evenCoefficient k) (2 * k) (weightPowSum P W k) +
      rePart (evenCoefficient k) (2 * k) (dAlg cF) :=
  SmoothForm.mpullback_injective_of_surjective (mk_smooth P) QuotientGroup.mk_surjective
    ((quotient_submersion P).surjective_mfderiv (by simp))
    ((pull_flagCharacterForm P W k).trans
      ((reTrace_curv_connK_pow P W k).symm.trans
        ((rePart_trS (evenCoefficient k) (2 * k) _).symm.trans
          ((congrArg (rePart (evenCoefficient k) (2 * k)) h).trans
            ((rePart_pullAlg _ (mk_smooth P) _ _ _).trans
              (congrArg (SmoothForm.mpullback _ (mk_smooth P)) (rePart_add _ _ _ _)))))))

theorem weightTerm_mem_realClosed (k : ℕ) :
    cst IF (Flag P) (evenCoefficient k) * weightPowSum P W k ∈
      realClosed (I := IF) (M := Flag P) :=
  cst_mul_sum_pow_mem_realClosed _ _ (fun _ => conjAlg_weightCurvF P _)
    (fun _ => dAlg_weightCurvF P _) (fun _ => gF_mem_center _ (weightCurvFHom_isHom P) _) k

theorem weightTerm_isHom (k : ℕ) :
    IsHom (2 * k) (cst IF (Flag P) (evenCoefficient k) * weightPowSum P W k) :=
  isHom_cst_mul_sum_pow _ _ (fun _ => weightCurvFHom_isHom P _) _ k

theorem rePart_weightPowSum_closed (k : ℕ) :
    rePart (evenCoefficient k) (2 * k) (weightPowSum P W k) ∈
      closedForms IF (Flag P) (2 * k) :=
  reC_component_closed (weightTerm_mem_realClosed P W k).2 (2 * k)

set_option maxHeartbeats 1000000 in
/-- **The Chern–Weil classes on the flag manifold.** The class of the pulled-back degree `2k`
Chern–Weil form of `W` is the class of the real part of `(i/2π)^k/k! · Σ_ν F_ν^k`. -/
theorem closedClass_flagCharacterForm (k : ℕ) :
    closedClass (flagCharacterForm P W k) =
      closedClass (rePart (evenCoefficient k) (2 * k) (weightPowSum P W k)) := by
  obtain ⟨cF, h⟩ := exists_flag_transgression P W k
  exact closedClass_eq_of_eq_add (flagCharacterForm_closed P W k)
    (rePart_weightPowSum_closed P W k) (flagCharacterForm_eq P W k cF h)
    (rePart_dAlg_mem_exactForms _ _ _)

/-! ### The total classes -/

set_option maxHeartbeats 1000000 in
theorem pullback_of_characterForm (k : ℕ) :
    pullback (flagToSpace P) (flagToSpace_smooth P)
        (DirectSum.of (deRhamCohomology IX X.M) (2 * k) (roughClass (characterForm P W k))) =
      DirectSum.of (deRhamCohomology IF (Flag P)) (2 * k)
        (closedClass (flagCharacterForm P W k)) :=
  (congrArg (fun c => pullback (flagToSpace P) (flagToSpace_smooth P)
      (DirectSum.of (deRhamCohomology IX X.M) (2 * k) c))
    ((roughClass_characterForm P W k).trans
      (closedClass_of_mem (charSmooth_closed P W k)).symm)).trans
    (pullback_of_closedClass (flagToSpace P) (flagToSpace_smooth P) (charSmooth_closed P W k))

set_option maxHeartbeats 1000000 in
/-- The Chern character of the weights of `W` on the flag manifold, by degree. -/
theorem chF_wch_eq :
    ((chF P (wch P W) : Subring.center RF) : RF) =
      ∑ k ∈ Finset.range (degreeBound P),
        cst IF (Flag P) (evenCoefficient k) * weightPowSum P W k :=
  gChHom_sum_single (weightCurvFHom P) (weightCurvFHom_isHom P) (degreeBound P)
    (flag_degreeBound_lt P) Finset.univ (coverWeights P W)

set_option maxHeartbeats 1000000 in
theorem reCl_chF_wch :
    reCl ((chF P (wch P W) : Subring.center RF) : RF) =
      ∑ k ∈ Finset.range (degreeBound P), DirectSum.of (deRhamCohomology IF (Flag P)) (2 * k)
        (closedClass (flagCharacterForm P W k)) :=
  (congrArg reCl (chF_wch_eq P W)).trans
    ((reCl_sum_even (degreeBound P)
      (fun k => cst IF (Flag P) (evenCoefficient k) * weightPowSum P W k)
      (weightTerm_mem_realClosed P W) (weightTerm_isHom P W)).trans
      (Finset.sum_congr rfl fun k _ =>
        congrArg (DirectSum.of (deRhamCohomology IF (Flag P)) (2 * k))
          (closedClass_flagCharacterForm P W k).symm))

set_option maxHeartbeats 1000000 in
theorem pullback_coverCharacter_eq_sum :
    pullback (flagToSpace P) (flagToSpace_smooth P) (coverCharacter P W) =
      ∑ k ∈ Finset.range (X.dim + 1), DirectSum.of (deRhamCohomology IF (Flag P)) (2 * k)
        (closedClass (flagCharacterForm P W k)) :=
  (map_sum (pullback (flagToSpace P) (flagToSpace_smooth P))
    (fun k => DirectSum.of (deRhamCohomology IX X.M) (2 * k)
      (roughClass (characterForm P W k))) (Finset.range (X.dim + 1))).trans
    (Finset.sum_congr rfl fun k _ => pullback_of_characterForm P W k)

set_option maxHeartbeats 1000000 in
theorem of_closedClass_flagCharacterForm_eq_zero (k : ℕ) (hk : X.dim + 1 ≤ k) :
    DirectSum.of (deRhamCohomology IF (Flag P)) (2 * k)
      (closedClass (flagCharacterForm P W k)) = 0 := by
  have hlt : finrank ℝ X.E < 2 * k := by
    have : X.dim = finrank ℝ X.E := rfl
    omega
  exact (pullback_of_characterForm P W k).symm.trans
    ((congrArg (pullback (flagToSpace P) (flagToSpace_smooth P))
      (of_eq_zero_of_lt hlt _)).trans (map_zero _))

set_option maxHeartbeats 1000000 in
/-- **The Chern–Weil character on the flag manifold.** The Chern–Weil character of the canonical
connection of `G → X`, pulled back to `G/T_K`, is the class of `Σ_ν exp(i/2π · F_ν)` over the
torus weights `ν` of `W`. -/
theorem pullback_coverCharacter :
    pullback (flagToSpace P) (flagToSpace_smooth P) (coverCharacter P W) =
      reCl ((chF P (wch P W) : Subring.center (FormAlg (model (FlagManifold.E P)) (Flag P) ℂ)) :
        FormAlg (model (FlagManifold.E P)) (Flag P) ℂ) := by
  have z2 : ∀ k, degreeBound P ≤ k → DirectSum.of (deRhamCohomology IF (Flag P)) (2 * k)
      (closedClass (flagCharacterForm P W k)) = 0 := fun k hk =>
    of_eq_zero_of_lt (by have := flag_degreeBound_lt P; omega) _
  exact (pullback_coverCharacter_eq_sum P W).trans
    ((sum_range_eq_of_zero _ (of_closedClass_flagCharacterForm_eq_zero P W)
      (Nat.le_add_right _ (degreeBound P))).trans
      ((sum_range_eq_of_zero _ z2 (Nat.le_add_left _ (X.dim + 1))).symm.trans
        (reCl_chF_wch P W).symm))

end CartanDetection
