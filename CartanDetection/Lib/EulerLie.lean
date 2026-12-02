module
public import CartanDetection.Lib.WeightCurvDescent
public import CartanDetection.Lib.Scalar
public import CartanDetection.Lib.SpinTransport
public import CartanDetection.Lib.CoverConnections
public import CartanDetection.Lib.RealClasses
public import CartanDetection.Lib.ProductFormula
public import CartanDetection.Lib.GramPermanent

/-! Lie-algebraic input for the Euler class of the flag manifold `G/T_K`.

* `RootFrame`: orthonormal root pairs `x α, y α` of `𝔨` for the positive roots of `𝔨`,
  which together with `Lie(T_K)` span `𝔨` (`exists_rootFrame`).
* The projections to `Lie(T_K)` of the brackets of the root vectors.
* Positivity of the permanent of the Gram matrix of the positive roots.
* The decomposition of the weight curvature `i/2π · d(iμ(pr_𝔱 θ))` on `G` into the products of
  the left-invariant one-forms dual to the root vectors and a left-invariant form which only
  depends on the `𝔭`-components. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff InnerProductSpace
namespace CartanDetection
namespace ToralCasimir
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {br : L →ₗ[ℝ] L →ₗ[ℝ] L} {k t : Submodule ℝ L}

/-- Orthonormal root pairs for the positive roots which together with the torus span `k`:
a basis-free form of `exists_adapted_basis`. -/
theorem exists_adapted_frame (d : ToralData br k t) (u₀ : t)
    (hreg : ∀ α ∈ roots br k t, α u₀ ≠ 0)
    (Φ : Finset (Module.Dual ℝ t)) (hΦ : ∀ α, α ∈ Φ ↔ α ∈ roots br k t ∧ 0 < α u₀) :
    ∃ x y : Φ → L,
      (∀ α, x α ∈ k ∧ y α ∈ k ∧ Pair br t α.val (x α) (y α) ∧ ⟪x α, x α⟫_ℝ = 1) ∧
      (∀ α β, α ≠ β → ⟪x α, x β⟫_ℝ = 0 ∧ ⟪y α, y β⟫_ℝ = 0) ∧
      (∀ α β, ⟪x α, y β⟫_ℝ = 0) ∧
      (∀ z ∈ k, ∃ w ∈ t, z = w + ∑ α, (⟪x α, z⟫_ℝ • x α + ⟪y α, z⟫_ℝ • y α)) ∧
      finrank ℝ k = finrank ℝ t + 2 * Φ.card := by
  obtain ⟨bt, x, y, b, hxy, hbt, hb⟩ := exists_adapted_basis d u₀ hreg Φ hΦ
  have hx (α) : (b (.inr (α, false)) : L) = x α := (hb α).1
  have hy (α) : (b (.inr (α, true)) : L) = y α := (hb α).2
  have hne (i j : Fin (finrank ℝ t) ⊕ Φ × Bool) (hij : i ≠ j) :
      ⟪(b i : L), (b j : L)⟫_ℝ = 0 := b.orthonormal.2 hij
  refine ⟨x, y, hxy, fun α β hαβ => ⟨?_, ?_⟩, fun α β => ?_, fun z hz => ?_, ?_⟩
  · have h := hne (.inr (α, false)) (.inr (β, false)) (by simpa using hαβ)
    rw [hx, hx] at h
    exact h
  · have h := hne (.inr (α, true)) (.inr (β, true)) (by simpa using hαβ)
    rw [hy, hy] at h
    exact h
  · have h := hne (.inr (α, false)) (.inr (β, true)) (by simp)
    rw [hx, hy] at h
    exact h
  · have h := congrArg k.subtype (b.sum_repr' ⟨z, hz⟩)
    simp only [map_sum, map_add, map_smul, Submodule.subtype_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_bool, Submodule.coe_inner, hbt, hx, hy] at h
    refine ⟨∑ j, ⟪(bt j : L), z⟫_ℝ • (bt j : L),
      t.sum_mem fun j _ => t.smul_mem _ (bt j).prop, ?_⟩
    refine h.symm.trans (congrArg _ (Finset.sum_congr rfl fun α _ => add_comm _ _))
  · have h := Module.finrank_eq_card_basis b.toBasis
    refine h.trans ?_
    simp [Fintype.card_sum, Fintype.card_prod, mul_comm]

end ToralCasimir

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem cst_mul_hom_aux (c : ℂ) (j : ℕ) (φ : SmoothForm I M (ℂ →L[ℂ] ℂ) j) :
    cst I M c * hom j φ = hom j (SmoothForm.mapCoeff (mulRight (cplxEnd c)) φ) :=
  (Subring.mem_center_iff.mp (cst_mem_center c) (hom j φ)).symm.trans
    (hom_mul_constElt j φ (cplxEnd c))

theorem smoothForm_sum_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
    (t : Finset ι) {k : ℕ} (τ : ι → SmoothForm I M F k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (∑ i ∈ t, τ i).1 x v = ∑ i ∈ t, (τ i).1 x v := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

theorem hom_finset_sum {ι : Type*} (t : Finset ι) (k : ℕ)
    (τ : ι → SmoothForm I M (ℂ →L[ℂ] ℂ) k) :
    hom k (∑ i ∈ t, τ i) = ∑ i ∈ t, hom k (τ i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact hom_zero k
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact hom_add k _ _

theorem mulRight_cplxEnd_apply (c : ℂ) (A : ℂ →L[ℂ] ℂ) :
    mulRight (cplxEnd c) A 1 = c * A 1 := by
  change A (cplxEnd c 1) = _
  rw [cplxEnd_apply]
  calc A c = A (c • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
    _ = c • A 1 := A.map_smul c 1
    _ = c * A 1 := smul_eq_mul _ _

theorem mulRight_cplxEnd_cxC_apply (c : ℂ) (r : ℝ) :
    mulRight (cplxEnd c) (cxC r) 1 = c * (r : ℂ) := by
  rw [mulRight_cplxEnd_apply, cxC_apply]
  simp

theorem chernScale_mul_I_neg (r : ℝ) :
    chernScale * (Complex.I * ((-r : ℝ) : ℂ)) = ((r / (2 * Real.pi) : ℝ) : ℂ) := by
  rw [chernScale]
  push_cast
  linear_combination (-(r : ℂ) / (2 * Real.pi)) * Complex.I_mul_I

end General

section Bilinear
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)

theorem bilin_sum_left {ι : Type*} (s : Finset ι) (f : ι → V) (z : V) :
    B (∑ i ∈ s, f i) z = ∑ i ∈ s, B (f i) z := by
  simp only [map_sum, LinearMap.sum_apply]

theorem bilin_sum_smul_right {ι : Type*} (s : Finset ι) (d : ι → ℝ) (f : ι → V) (u : V) :
    B u (∑ i ∈ s, d i • f i) = ∑ i ∈ s, d i * B u (f i) := by
  simp only [map_sum, map_smul, smul_eq_mul]

theorem bilin_smul_sub_left (c a b : ℝ) (x y z : V) :
    B (c • (a • y - b • x)) z = c * (a * B y z - b * B x z) := by
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]

end Bilinear

variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "RG" => FormAlg IG P.group.G ℂ
set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite P).toFinset

/-! ### Projections and the metric -/

/-- An element of `𝔤` whose pairings with `Lie(T_K)` agree with those of `w ∈ Lie(T_K)` projects
to `w`. -/
theorem prT_eq_of_metric (z w : P.group.E) (hw : w ∈ torusLie P)
    (h : ∀ u ∈ torusLie P, P.B u z = P.B u w) : prT P z = w := by
  have hn : z - w ∈ WeylBlock.normal P := by
    intro u hu
    exact ((P.B u).map_sub z w).trans (sub_eq_zero.mpr (h u hu))
  have hz : z = w + (z - w) := by abel
  rw [hz, map_add, prT_of_mem P w hw, prT_normal P _ hn, add_zero]

theorem metric_weightSharp (μ : Weight P) (u : P.group.E) (hu : u ∈ torusLie P) :
    P.B u (weightSharp P μ : P.group.E) = μ ⟨u, hu⟩ :=
  (P.symmB _ _).trans (weightSharp_spec P μ ⟨u, hu⟩)

theorem tangent_le_normal (p : P.group.E) (hp : p ∈ sigmaEigenspace P (-1)) :
    p ∈ WeylBlock.normal P := fun u hu => metric_fixed_tangent P u p (torusLie_le P hu) hp

/-- `pr_𝔱 [𝔨, 𝔭] = 0`. -/
theorem prT_bracket_fixed_tangent (k p : P.group.E) (hk : k ∈ sigmaEigenspace P 1)
    (hp : p ∈ sigmaEigenspace P (-1)) : prT P (groupBracket P.group k p) = 0 :=
  prT_normal P _ (tangent_le_normal P _ (bracket_fixed_tangent P k p hk hp))

theorem prT_prK (z : P.group.E) : prT P (prK P z) = prT P z := by
  have h := congrArg (prT P) (prK_add_tangentProjection P z)
  rw [map_add, prT_normal P _ (tangent_le_normal P _ (tangentProjection_mem P z)), add_zero] at h
  exact h

theorem metric_prK (a k : P.group.E) (hk : k ∈ sigmaEigenspace P 1) :
    P.B (prK P a) k = P.B a k := by
  have h := (LinearMap.map_add₂ P.B (prK P a) (tangentProjection P a) k).symm.trans
    (congrArg (fun z => P.B z k) (prK_add_tangentProjection P a))
  have h0 : P.B (tangentProjection P a) k = 0 := (P.symmB (tangentProjection P a) k).trans
    (metric_fixed_tangent P k _ hk (tangentProjection_mem P a))
  rw [h0, add_zero] at h
  exact h

/-! ### Root pairs -/

/-- Orthonormal root pairs of `𝔨` for the positive roots, spanning `𝔨` together with
`Lie(T_K)`. -/
structure RootFrame where
  /-- The first root vector of the plane of `α`. -/
  x : Φ → P.group.E
  /-- The second root vector of the plane of `α`. -/
  y : Φ → P.group.E
  x_mem : ∀ α, x α ∈ sigmaEigenspace P 1
  y_mem : ∀ α, y α ∈ sigmaEigenspace P 1
  rot : ∀ α : Φ, IsRotationPair (α : Weight P) (x α) (y α)
  xx_self : ∀ α, P.B (x α) (x α) = 1
  yy_self : ∀ α, P.B (y α) (y α) = 1
  xx_ne : ∀ α β, α ≠ β → P.B (x α) (x β) = 0
  yy_ne : ∀ α β, α ≠ β → P.B (y α) (y β) = 0
  xy : ∀ α β, P.B (x α) (y β) = 0
  tx : ∀ u ∈ torusLie P, ∀ α, P.B u (x α) = 0
  ty : ∀ u ∈ torusLie P, ∀ α, P.B u (y α) = 0
  expand : ∀ k ∈ sigmaEigenspace P 1,
    k = prT P k + ∑ α, (P.B k (x α) • x α + P.B k (y α) • y α)

theorem positiveRoot_ne_zero (α : Φ) : (α : Weight P) ≠ 0 :=
  ((positiveRootsK_finite P).mem_toFinset.mp α.prop).1.1

set_option maxHeartbeats 1000000 in
/-- Root pairs exist, and `dim 𝔨 = rk + 2 |Φ⁺|`. -/
theorem exists_rootFrame_finrank :
    Nonempty (RootFrame P) ∧
      finrank ℝ (sigmaEigenspace P 1) = finrank ℝ (torusLie P) + 2 * (Φ).card := by
  have hreg : ∀ α ∈ ToralCasimir.roots (bBracket P) (kB P) (tB P), α (chamberPoint P) ≠ 0 := by
    rintro α ⟨h0, x, _, y, _, hx0, hp⟩
    exact chamberRegular P α ⟨h0, x, trivial, y, trivial, hx0, hp⟩
  obtain ⟨x, y, hxy, hne, hxy0, hex, hdim⟩ := ToralCasimir.exists_adapted_frame (toralData P)
    (chamberPoint P) hreg Φ (fun α => (positiveRootsK_finite P).mem_toFinset)
  have hα0 (α : Φ) : (α : Weight P) ≠ 0 := positiveRoot_ne_zero P α
  have htx (u : P.group.E) (hu : u ∈ torusLie P) (α : Φ) : P.B u (x α) = 0 :=
    (P.symmB _ _).trans (((hxy α).2.2.1).orth_torus (toralData P) (hα0 α) u hu).1
  have hty (u : P.group.E) (hu : u ∈ torusLie P) (α : Φ) : P.B u (y α) = 0 :=
    (P.symmB _ _).trans (((hxy α).2.2.1).orth_torus (toralData P) (hα0 α) u hu).2
  have hexp (k : P.group.E) (hk : k ∈ sigmaEigenspace P 1) :
      k = prT P k + (∑ α : Φ, (P.B k (x α) • (x α : P.group.E) + P.B k (y α) • (y α : P.group.E)) : P.group.E) := by
    obtain ⟨w, hw, hk'⟩ := hex k hk
    have hN : (∑ α : Φ, (P.B k (x α) • (x α : P.group.E) + P.B k (y α) • (y α : P.group.E)) : P.group.E) ∈
        WeylBlock.normal P :=
      Submodule.sum_mem _ fun α _ => Submodule.add_mem _
        (Submodule.smul_mem _ _ fun u hu => htx u hu α)
        (Submodule.smul_mem _ _ fun u hu => hty u hu α)
    have hk'' : k = w + ∑ α : Φ, (P.B k (x α) • (x α : P.group.E) + P.B k (y α) • (y α : P.group.E)) :=
      hk'.trans (congrArg _ (Finset.sum_congr rfl fun α _ => by
        rw [show ⟪x α, k⟫_ℝ = P.B k (x α) from P.symmB _ _,
          show ⟪y α, k⟫_ℝ = P.B k (y α) from P.symmB _ _]))
    have hp : prT P k = w :=
      (congrArg (prT P) hk'').trans (((prT P).map_add w _).trans
        ((congrArg₂ (· + ·) (prT_of_mem P w hw) (prT_normal P _ hN)).trans (add_zero w)))
    exact hk''.trans (congrArg (· + ∑ α : Φ, (P.B k (x α) • (x α : P.group.E) + P.B k (y α) • (y α : P.group.E))) hp.symm)
  exact ⟨⟨{
    x := x
    y := y
    x_mem := fun α => (hxy α).1
    y_mem := fun α => (hxy α).2.1
    rot := fun α => (hxy α).2.2.1
    xx_self := fun α => (hxy α).2.2.2
    yy_self := fun α => (((hxy α).2.2.1).norm_eq (toralData P) (hα0 α)).symm.trans (hxy α).2.2.2
    xx_ne := fun α β hαβ => (hne α β hαβ).1
    yy_ne := fun α β hαβ => (hne α β hαβ).2
    xy := hxy0
    tx := htx
    ty := hty
    expand := hexp }⟩, hdim⟩

theorem exists_rootFrame : Nonempty (RootFrame P) := (exists_rootFrame_finrank P).1

theorem finrank_fixed_eq :
    finrank ℝ (sigmaEigenspace P 1) = finrank ℝ (torusLie P) + 2 * (Φ).card :=
  (exists_rootFrame_finrank P).2

/-! ### Brackets of root vectors projected to the torus -/

variable {P}

namespace RootFrame
variable (R : RootFrame P)

theorem bracket_x (u : P.group.E) (hu : u ∈ torusLie P) (α : Φ) :
    groupBracket P.group u (R.x α) = (α : Weight P) ⟨u, hu⟩ • R.y α :=
  (R.rot α ⟨u, hu⟩).1

theorem bracket_y (u : P.group.E) (hu : u ∈ torusLie P) (α : Φ) :
    groupBracket P.group u (R.y α) = -(α : Weight P) ⟨u, hu⟩ • R.x α :=
  (R.rot α ⟨u, hu⟩).2

theorem metric_torus_bracket_x (u : P.group.E) (hu : u ∈ torusLie P) (α : Φ) (z : P.group.E) :
    P.B u (groupBracket P.group (R.x α) z) = (α : Weight P) ⟨u, hu⟩ * P.B (R.y α) z :=
  (metric_bracket P u (R.x α) z).symm.trans
    ((congrArg (fun w => P.B w z) (R.bracket_x u hu α)).trans
      (LinearMap.map_smul₂ P.B _ _ z))

theorem metric_torus_bracket_y (u : P.group.E) (hu : u ∈ torusLie P) (α : Φ) (z : P.group.E) :
    P.B u (groupBracket P.group (R.y α) z) = -(α : Weight P) ⟨u, hu⟩ * P.B (R.x α) z :=
  (metric_bracket P u (R.y α) z).symm.trans
    ((congrArg (fun w => P.B w z) (R.bracket_y u hu α)).trans
      (LinearMap.map_smul₂ P.B _ _ z))

/-- `pr_𝔱 [x_α, y_α] = α^♯`. -/
theorem prT_bracket_x_y_self (α : Φ) :
    prT P (groupBracket P.group (R.x α) (R.y α)) = (weightSharp P α : P.group.E) :=
  prT_eq_of_metric P _ _ (weightSharp P α).prop fun u hu =>
    (R.metric_torus_bracket_x u hu α _).trans
      (((congrArg (_ * ·) (R.yy_self α)).trans (mul_one _)).trans
        (metric_weightSharp P α u hu).symm)

theorem prT_bracket_x_y_ne (α β : Φ) (h : α ≠ β) :
    prT P (groupBracket P.group (R.x α) (R.y β)) = 0 :=
  prT_eq_of_metric P _ _ (Submodule.zero_mem _) fun u hu =>
    (R.metric_torus_bracket_x u hu α _).trans
      (((congrArg (_ * ·) (R.yy_ne α β h)).trans (mul_zero _)).trans ((P.B u).map_zero).symm)

/-- `pr_𝔱 [x_α, y_β] = δ_{αβ} α^♯`. -/
theorem prT_bracket_x_y [DecidableEq Φ] (α β : Φ) :
    prT P (groupBracket P.group (R.x α) (R.y β)) =
      if α = β then (weightSharp P α : P.group.E) else 0 := by
  by_cases h : α = β
  · subst h
    simpa using R.prT_bracket_x_y_self α
  · simpa [h] using R.prT_bracket_x_y_ne α β h

/-- `pr_𝔱 [x_α, x_β] = 0`. -/
theorem prT_bracket_x_x (α β : Φ) : prT P (groupBracket P.group (R.x α) (R.x β)) = 0 :=
  prT_eq_of_metric P _ _ (Submodule.zero_mem _) fun u hu =>
    (R.metric_torus_bracket_x u hu α _).trans
      (((congrArg (_ * ·) ((P.symmB _ _).trans (R.xy β α))).trans (mul_zero _)).trans
        ((P.B u).map_zero).symm)

/-- `pr_𝔱 [y_α, y_β] = 0`. -/
theorem prT_bracket_y_y (α β : Φ) : prT P (groupBracket P.group (R.y α) (R.y β)) = 0 :=
  prT_eq_of_metric P _ _ (Submodule.zero_mem _) fun u hu =>
    (R.metric_torus_bracket_y u hu α _).trans
      (((congrArg (_ * ·) (R.xy α β)).trans (mul_zero _)).trans ((P.B u).map_zero).symm)

/-- The bracket of a torus element with an element of `𝔨` in terms of the root pairs. -/
theorem torus_bracket (u : P.group.E) (hu : u ∈ torusLie P) (k : P.group.E)
    (hk : k ∈ sigmaEigenspace P 1) :
    groupBracket P.group u k = ∑ α : Φ, (α : Weight P) ⟨u, hu⟩ •
      (P.B k (R.x α) • R.y α - P.B k (R.y α) • R.x α) := by
  have h := congrArg (bracketL P u) (R.expand k hk)
  refine h.trans ?_
  have h0 : bracketL P u (prT P k) = 0 := torusLie_abelian P _ _ hu (prT_mem P k)
  rw [map_add, map_sum, h0, zero_add]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : bracketL P u (R.x α) = (α : Weight P) ⟨u, hu⟩ • R.y α := R.bracket_x u hu α
  have h2 : bracketL P u (R.y α) = -(α : Weight P) ⟨u, hu⟩ • R.x α := R.bracket_y u hu α
  rw [map_add, map_smul, map_smul, h1, h2]
  module

/-- `pr_𝔱 [k, k']` for `k, k' ∈ 𝔨` in terms of the root pairs. -/
theorem prT_bracket_fixed (k k' : P.group.E) (hk : k ∈ sigmaEigenspace P 1) :
    prT P (groupBracket P.group k k') = ∑ α : Φ,
      (P.B k (R.x α) * P.B k' (R.y α) - P.B k (R.y α) * P.B k' (R.x α)) •
        (weightSharp P α : P.group.E) := by
  refine prT_eq_of_metric P _ _
    (Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (weightSharp P α).prop) fun u hu => ?_
  refine (metric_bracket P u k k').symm.trans ?_
  rw [R.torus_bracket u hu k hk]
  refine (bilin_sum_left P.B _ _ k').trans ((Finset.sum_congr rfl fun α _ => ?_).trans
    (bilin_sum_smul_right P.B _ _ _ u).symm)
  refine (bilin_smul_sub_left P.B _ _ _ _ _ k').trans ?_
  rw [metric_weightSharp P α u hu, P.symmB (R.y α) k', P.symmB (R.x α) k']
  ring

/-- `pr_𝔱 [a, b]` is the sum of the contributions of the root planes and of the
`𝔭`-components. -/
theorem prT_bracket (a b : P.group.E) :
    prT P (groupBracket P.group a b) = ∑ α : Φ,
        (P.B a (R.x α) * P.B b (R.y α) - P.B a (R.y α) * P.B b (R.x α)) •
          (weightSharp P α : P.group.E) +
      prT P (groupBracket P.group (tangentProjection P a) (tangentProjection P b)) := by
  have h := congrArg (prT P) (prK_bracket P a b)
  rw [prT_prK, map_add, R.prT_bracket_fixed _ _ (prK_mem P a)] at h
  refine h.trans (congrArg (· + _) (Finset.sum_congr rfl fun α _ => ?_))
  rw [metric_prK P a _ (R.x_mem α), metric_prK P a _ (R.y_mem α),
    metric_prK P b _ (R.x_mem α), metric_prK P b _ (R.y_mem α)]

end RootFrame

variable (P)

/-! ### Positivity of the permanent -/

/-- The permanent of the Gram matrix of the positive roots of `𝔨` is positive. -/
theorem permanent_positiveRoots_pos [DecidableEq Φ] :
    0 < (Matrix.of fun (α β : Φ) => (α : Weight P) (weightSharp P β)).permanent := by
  have h := permanent_bilin_gram_pos (ι := Φ) (P.B.restrict (torusLie P))
    (fun x y => P.symmB _ _)
    (fun x hx => P.posB _ fun h0 => hx (Subtype.ext h0))
    (fun α : Φ => weightSharp P α)
    (fun α => (weightSharp P).map_ne_zero_iff.mpr (positiveRoot_ne_zero P α))
  have he : (Matrix.of fun (α β : Φ) => (α : Weight P) (weightSharp P β)) =
      Matrix.of fun (α β : Φ) => P.B.restrict (torusLie P) (weightSharp P α) (weightSharp P β) := by
    ext α β
    exact (weightSharp_spec P α (weightSharp P β)).symm
  rw [he]
  exact h

/-! ### The weight curvature at the identity -/

/-- `x ↦ μ(pr_𝔱 x)` as a linear functional on `𝔤`. -/
def weightT (μ : Weight P) : P.group.E →ₗ[ℝ] ℝ :=
  μ ∘ₗ (prT P).toLinearMap.codRestrict (torusLie P) (prT_mem P)

theorem weightT_apply (μ : Weight P) (z : P.group.E) :
    weightT P μ z = μ ⟨prT P z, prT_mem P z⟩ := rfl

theorem weightT_of_mem (μ : Weight P) (u : torusLie P) : weightT P μ (u : P.group.E) = μ u :=
  congrArg μ (Subtype.ext (prT_of_mem P u u.prop))

theorem weightT_prT (μ : Weight P) (z : P.group.E) : weightT P μ (prT P z) = weightT P μ z :=
  congrArg μ (Subtype.ext (prT_of_mem P _ (prT_mem P z)))

theorem weightCoeff_neg_apply (μ : Weight P) (z : P.group.E) :
    weightCoeff P μ (-z) 1 = Complex.I * ((-weightT P μ z : ℝ) : ℂ) := by
  rw [weightCoeff_apply, ← weightT_apply, map_neg]

/-- `B(v, ·)` as a continuous linear functional on `𝔤`. -/
def metricDual (v : P.group.E) : P.group.E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (P.B v)

theorem metricDual_apply (v w : P.group.E) : metricDual P v w = P.B v w := rfl

/-- `(a, b) ↦ -½ · i/2π · iμ(pr_𝔱 [a, b])`; its paired wedge with the projection to `𝔭` is
`eulerRest`. -/
def eulerPairing (μ : Weight P) : P.group.E →L[ℝ] P.group.E →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  (ContinuousLinearMap.compL ℝ P.group.E P.group.E (ℂ →L[ℂ] ℂ)
    ((-(2 : ℝ)⁻¹) • (mulRight (cplxEnd chernScale) ∘L weightCoeff P μ))) ∘L bracketL P

theorem eulerPairing_apply (μ : Weight P) (a b : P.group.E) :
    eulerPairing P μ a b = (-(2 : ℝ)⁻¹) •
      mulRight (cplxEnd chernScale) (weightCoeff P μ (groupBracket P.group a b)) := rfl

/-- The part of the weight curvature `i/2π · F_μ` at the identity coming from `𝔭`:
`(a, b) ↦ 1/2π · μ(pr_𝔱 [a_𝔭, b_𝔭])` as a scalar endomorphism. -/
def eulerRest (μ : Weight P) : P.group.E [⋀^Fin 2]→L[ℝ] (ℂ →L[ℂ] ℂ) :=
  ContinuousAlternatingMap.pairedWedge (eulerPairing P μ) (eulerPairing P μ).continuous₂
    (ContinuousAlternatingMap.ofSubsingleton ℝ P.group.E P.group.E (0 : Fin 1)
      (tangentProjection P))
    (ContinuousAlternatingMap.ofSubsingleton ℝ P.group.E P.group.E (0 : Fin 1)
      (tangentProjection P))

theorem eulerRest_apply (μ : Weight P) (a b : P.group.E) :
    eulerRest P μ ![a, b] = mulRight (cplxEnd chernScale) (weightCoeff P μ
      (-groupBracket P.group (tangentProjection P a) (tangentProjection P b))) := by
  have hs : groupBracket P.group (tangentProjection P b) (tangentProjection P a) =
      -groupBracket P.group (tangentProjection P a) (tangentProjection P b) :=
    groupBracket_skew P _ _
  have h := ContinuousAlternatingMap.pairedWedge_apply_one_one
    (eulerPairing P μ).continuous₂
    (ContinuousAlternatingMap.ofSubsingleton ℝ P.group.E P.group.E (0 : Fin 1)
      (tangentProjection P))
    (ContinuousAlternatingMap.ofSubsingleton ℝ P.group.E P.group.E (0 : Fin 1)
      (tangentProjection P)) a b
  refine h.trans ?_
  change eulerPairing P μ (tangentProjection P a) (tangentProjection P b) -
    eulerPairing P μ (tangentProjection P b) (tangentProjection P a) = _
  rw [eulerPairing_apply, eulerPairing_apply, hs, map_neg, map_neg]
  module

/-- The scalar value: `eulerRest μ (a, b) = 1/2π · μ(pr_𝔱 [a_𝔭, b_𝔭])`. -/
theorem eulerRest_apply_one (μ : Weight P) (a b : P.group.E) :
    eulerRest P μ ![a, b] 1 = ((weightT P μ (groupBracket P.group (tangentProjection P a)
      (tangentProjection P b)) / (2 * Real.pi) : ℝ) : ℂ) := by
  rw [eulerRest_apply, mulRight_cplxEnd_apply, weightCoeff_neg_apply, chernScale_mul_I_neg]

/-- `eulerRest` only depends on the `𝔭`-components. -/
theorem eulerRest_tangentProjection (μ : Weight P) (a : Fin 2 → P.group.E) :
    eulerRest P μ a = eulerRest P μ (fun i => tangentProjection P (a i)) := by
  have ha : a = ![a 0, a 1] := by
    funext i
    fin_cases i <;> rfl
  have ha' : (fun i => tangentProjection P (a i)) =
      ![tangentProjection P (a 0), tangentProjection P (a 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [ha', eulerRest_apply, tangentProjection_idem, tangentProjection_idem, ← eulerRest_apply,
    ← ha]

variable {P}

namespace RootFrame
variable (R : RootFrame P)

/-- `μ(pr_𝔱 [a, b])` in terms of the root pairs and the `𝔭`-components. -/
theorem weightT_bracket (μ : Weight P) (a b : P.group.E) :
    weightT P μ (groupBracket P.group a b) = ∑ α : Φ,
        (P.B (R.x α) a * P.B (R.y α) b - P.B (R.x α) b * P.B (R.y α) a) *
          μ (weightSharp P α) +
      weightT P μ (groupBracket P.group (tangentProjection P a) (tangentProjection P b)) := by
  rw [← weightT_prT, R.prT_bracket a b, map_add, map_sum, weightT_prT]
  refine congrArg (· + _) (Finset.sum_congr rfl fun α _ => ?_)
  rw [map_smul, weightT_of_mem, smul_eq_mul, P.symmB (R.x α) a, P.symmB (R.y α) b,
    P.symmB (R.x α) b, P.symmB (R.y α) a]
  ring

/-- The decomposition of `i/2π · F_μ` at the identity. -/
theorem curv_alg (μ : Weight P) (a b : P.group.E) :
    mulRight (cplxEnd chernScale) (weightCoeff P μ (-groupBracket P.group a b)) =
      ∑ α : Φ, mulRight (cplxEnd (((μ (weightSharp P α) / (2 * Real.pi) : ℝ) : ℂ)))
          (cxC (P.B (R.x α) a * P.B (R.y α) b - P.B (R.x α) b * P.B (R.y α) a)) +
        eulerRest P μ ![a, b] := by
  refine ContinuousLinearMap.ext_ring ?_
  rw [_root_.add_apply, _root_.sum_apply, eulerRest_apply_one,
    mulRight_cplxEnd_apply, weightCoeff_neg_apply, chernScale_mul_I_neg, R.weightT_bracket μ a b]
  simp only [mulRight_cplxEnd_cxC_apply]
  rw [add_div, Finset.sum_div]
  push_cast
  refine congrArg (· + _) (Finset.sum_congr rfl fun α _ => ?_)
  ring

/-- The left-invariant one-form dual to `x_α`. -/
def xi (α : Φ) : SmoothForm IG P.group.G ℝ 1 := leftOneForm P.group (metricDual P (R.x α))

/-- The left-invariant one-form dual to `y_α`. -/
def eta (α : Φ) : SmoothForm IG P.group.G ℝ 1 := leftOneForm P.group (metricDual P (R.y α))

theorem wedge_xi_eta_apply (α : Φ) (g : P.group.G) (v : Fin 2 → TangentSpace IG g) :
    (SmoothForm.wedge (R.xi α) (R.eta α)).1 g v =
      P.B (R.x α) (toIdentity P g (v 0)) * P.B (R.y α) (toIdentity P g (v 1)) -
        P.B (R.x α) (toIdentity P g (v 1)) * P.B (R.y α) (toIdentity P g (v 0)) := by
  rw [SmoothForm.wedge_def, wedgeWith_one_one_apply]
  rfl

set_option maxHeartbeats 1000000 in
/-- The decomposition of the weight curvature as a form on `G`. -/
theorem weightCurvG_decomp (μ : Weight P) :
    SmoothForm.mapCoeff (mulRight (cplxEnd chernScale)) (weightCurvG P μ) =
      ∑ α : Φ, SmoothForm.mapCoeff
          (mulRight (cplxEnd (((μ (weightSharp P α) / (2 * Real.pi) : ℝ) : ℂ))))
          (SmoothForm.mapCoeff cxC (SmoothForm.wedge (R.xi α) (R.eta α))) +
        linv P.group (eulerRest P μ) := by
  apply Subtype.ext
  funext g
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : (fun i => toIdentity P g (v i)) = ![toIdentity P g (v 0), toIdentity P g (v 1)] := by
    funext i
    fin_cases i <;> rfl
  have h1 : (SmoothForm.mapCoeff (mulRight (cplxEnd chernScale)) (weightCurvG P μ)).1 g v =
      mulRight (cplxEnd chernScale) (weightCoeff P μ
        (-groupBracket P.group (toIdentity P g (v 0)) (toIdentity P g (v 1)))) :=
    (mapCoeff_apply' _ _ g v).trans (congrArg _ (weightCurvG_apply P μ g v))
  have h2 : (linv P.group (eulerRest P μ)).1 g v =
      eulerRest P μ ![toIdentity P g (v 0), toIdentity P g (v 1)] :=
    (linv_apply P.group (eulerRest P μ) g v).trans (congrArg (eulerRest P μ) hv)
  have h3 (α : Φ) : (SmoothForm.mapCoeff
        (mulRight (cplxEnd (((μ (weightSharp P α) / (2 * Real.pi) : ℝ) : ℂ))))
        (SmoothForm.mapCoeff cxC (SmoothForm.wedge (R.xi α) (R.eta α)))).1 g v =
      mulRight (cplxEnd (((μ (weightSharp P α) / (2 * Real.pi) : ℝ) : ℂ)))
        (cxC (P.B (R.x α) (toIdentity P g (v 0)) * P.B (R.y α) (toIdentity P g (v 1)) -
          P.B (R.x α) (toIdentity P g (v 1)) * P.B (R.y α) (toIdentity P g (v 0)))) :=
    (mapCoeff_apply' _ _ g v).trans (congrArg _ ((mapCoeff_apply' _ _ g v).trans
      (congrArg cxC (R.wedge_xi_eta_apply α g v))))
  refine h1.trans ((R.curv_alg μ _ _).trans ?_)
  refine (congrArg₂ (· + ·) ((Finset.sum_congr rfl fun α _ => (h3 α).symm).trans
    (smoothForm_sum_apply Finset.univ _ g v).symm) h2.symm)

/-- The decomposition of `i/2π · F_μ` on `G`: the root planes contribute the products
`μ(α^♯)/2π · ξ_α ∧ η_α` of the dual left-invariant one-forms, and the remainder is the
left-invariant form `eulerRest`, which only depends on the `𝔭`-components. -/
theorem zW_decomp (μ : Weight P) :
    cst IG P.group.G chernScale * dAlg (weightConn P μ) =
      ∑ α : Φ, cst IG P.group.G (((μ (weightSharp P α) / (2 * Real.pi) : ℝ) : ℂ)) *
          (cx 1 (R.xi α) * cx 1 (R.eta α)) +
        hom 2 (linv P.group (eulerRest P μ)) := by
  have hL : cst IG P.group.G chernScale * dAlg (weightConn P μ) =
      hom 2 (SmoothForm.mapCoeff (mulRight (cplxEnd chernScale)) (weightCurvG P μ)) :=
    (congrArg (cst IG P.group.G chernScale * ·) (dAlg_weightConn P μ)).trans
      (cst_mul_hom_aux _ 2 _)
  have hT (α : Φ) : cst IG P.group.G (((μ (weightSharp P α) / (2 * Real.pi) : ℝ) : ℂ)) *
        (cx 1 (R.xi α) * cx 1 (R.eta α)) =
      hom 2 (SmoothForm.mapCoeff
        (mulRight (cplxEnd (((μ (weightSharp P α) / (2 * Real.pi) : ℝ) : ℂ))))
        (SmoothForm.mapCoeff cxC (SmoothForm.wedge (R.xi α) (R.eta α)))) :=
    (congrArg (cst IG P.group.G _ * ·) (cx_wedge (R.xi α) (R.eta α)).symm).trans
      (cst_mul_hom_aux _ 2 _)
  refine hL.trans ((congrArg (hom 2) (R.weightCurvG_decomp μ)).trans ((hom_add 2 _ _).trans ?_))
  exact congrArg (· + _) ((hom_finset_sum Finset.univ 2 _).trans
    (Finset.sum_congr rfl fun α _ => (hT α).symm))

end RootFrame

variable (P)

end CartanDetection
