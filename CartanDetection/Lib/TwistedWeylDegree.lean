module
public import CartanDetection.Lib.TwistedWeylVolume
public import TauCeti.Geometry.Manifold.Degree.Global
public import TauCeti.Geometry.Manifold.Orientation.TopForm
public import TauCeti.Geometry.Manifold.Orientation.LinearEquiv
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Sard.EqualDimension
public import TauCeti.Geometry.Manifold.RegularValue.Fibre
public import CartanDetection.Lib.SubgroupTangent

/-! Twisted Weyl degree: the twisted Weyl map `Ψ : G/T_K × T_K → G`, `(gT_K, t) ↦ g t σ(g)⁻¹`, has nonzero
degree. The orientations are those of the bi-invariant volume form of `G` and of the top form
`vol_N` on `G/T_K × T_K`; since `Ψ^* vol_G = D · vol_N` with `D ≥ 0`, every regular point has
orientation sign `+1`, and there is a regular point. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "JN" => flagTorusModel P
local notation "NN" => Flag P × TK P
set_option quotPrecheck false in
local notation "Psi" => ((twistedWeylMap P).val : Flag P × TK P → P.group.G)

theorem flagTorus_finrank :
    finrank ℝ (FlagManifold.E P × WeylBlock.torusModel P) = finrank ℝ P.group.E := by
  have h1 := quotient_finrank_add P.group (isotropyTorus P) (FlagManifold.closedTorus P)
  have h2 := finrank_subgroupLie P.group (isotropyTorus P) (WeylBlock.torusData P)
  rw [Module.finrank_prod]
  change finrank ℝ (FlagManifold.E P) + finrank ℝ (WeylBlock.torusModel P) = P.group.dim
  rw [← h1, h2]

/-- The orientation of `G` defined by the bi-invariant volume form. -/
def oG : Manifold.Orientation IG P.group.G (Fin P.group.dim) :=
  Manifold.Orientation.ofTopForm rfl (volG P) ((volG_smooth P).of_le (by simp)) (volG_ne_zero P)

/-- The orientation of `G/T_K × T_K` defined by the top form `vol_N`. -/
def oN : Manifold.Orientation JN NN (Fin P.group.dim) :=
  Manifold.Orientation.ofTopForm (flagTorus_finrank P) (volN P)
    ((volN_smooth P).of_le (by simp)) (volN_ne_zero P)

set_option maxHeartbeats 1600000 in
theorem weylJac_ne_zero_of_invertible (x : NN) (h : (mfderiv JN IG Psi x).IsInvertible) :
    weylJac P x ≠ 0 := by
  intro h0
  have hpb : mpullback JN IG Psi (volG P) x = weylJac P x • volN P x :=
    congrFun (mpullback_twistedWeyl_volG P) x
  obtain ⟨D, hD⟩ := h
  apply volG_ne_zero P (Psi x)
  ext w
  have hw : ∀ i, mfderiv JN IG Psi x (D.symm (w i)) = w i := fun i =>
    (DFunLike.congr_fun hD (D.symm (w i))).symm.trans (D.apply_symm_apply (w i))
  have h1 := mpullback_apply (I := JN) (I' := IG) Psi (volG P) x (fun i => D.symm (w i))
  have h2 : (mpullback JN IG Psi (volG P) x) (fun i => D.symm (w i)) =
      weylJac P x * (volN P x) (fun i => D.symm (w i)) := DFunLike.congr_fun hpb _
  rw [h0, zero_mul] at h2
  exact ((congrArg (volG P (Psi x)) (funext hw)).symm.trans h1.symm).trans h2

/-- The twisted Weyl map preserves orientation wherever its differential is invertible. -/
theorem preserving_of_invertible (x : NN) (h : (mfderiv JN IG Psi x).IsInvertible) :
    (oN P).IsOrientationPreservingAt (oG P) Psi x :=
  Manifold.Orientation.isOrientationPreservingAt_ofTopForm_of_mpullback_eq_smul
    (flagTorus_finrank P) rfl _ (volN_ne_zero P) _ (volG_ne_zero P)
    ((weylJac_nonneg P x).lt_of_ne' (weylJac_ne_zero_of_invertible P x h))
    (congrFun (mpullback_twistedWeyl_volG P) x)

theorem sign_eq_one_of_regular (x : NN) (h : IsRegularPoint JN IG Psi x) :
    Manifold.Orientation.orientationSign (oN P) (oG P) Psi x = 1 :=
  Manifold.Orientation.orientationSign_of_isOrientationPreservingAt (preserving_of_invertible P x
    ((isRegularPoint_iff_isInvertible_mfderiv (flagTorus_finrank P)).mp h))

/-- Some regular value of the twisted Weyl map is attained. -/
theorem exists_regularValue_mem_range :
    ∃ y, IsRegularValue JN IG Psi y ∧ y ∈ Set.range Psi := by
  obtain ⟨t, ht⟩ := WeylBlock.regularPoint_exists P
  obtain ⟨D, hD⟩ := (isRegularPoint_iff_isInvertible_mfderiv (flagTorus_finrank P)).mp ht
  have hld : IsLocalDiffeomorphAt JN IG 1 Psi (((1 : P.group.G) : Flag P), t) :=
    isLocalDiffeomorphAt_of_mfderiv_eq ((twistedWeyl_smooth P).of_le (by simp)).contMDiffOn
      isOpen_univ (Set.mem_univ _) BoundarylessManifold.isInteriorPoint le_rfl hD
  obtain ⟨y, hyT, hyR⟩ := (dense_isRegularValue (flagTorus_finrank P)
    ((twistedWeyl_smooth P).mdifferentiable (by simp))).inter_open_nonempty _
    hld.localInverse_open_source ⟨_, hld.localInverse_mem_source⟩
  exact ⟨y, hyR, hld.localInverse y, hld.localInverse_right_inv hyT⟩

theorem twistedWeyl_proper : IsProperMap Psi := (twistedWeylMap P).val.continuous.isProperMap

/-- At an attained regular value the signed count is positive. -/
theorem degreeAtRegularValue_pos {y : P.group.G} (hy : IsRegularValue JN IG Psi y)
    (hr : y ∈ Set.range Psi) : 0 < degreeAtRegularValue (oN P) (oG P) Psi y := by
  have hfin := hy.finite_preimage_of_isProperMap (flagTorus_finrank P) (twistedWeyl_proper P)
  rw [degreeAtRegularValue_eq_sum_of_finite hfin,
    Finset.sum_congr rfl fun x hx => sign_eq_one_of_regular P x
      (hy.isRegularPoint ((Set.Finite.mem_toFinset hfin).mp hx)),
    Finset.sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨x, hx⟩ := hr
  exact_mod_cast Finset.card_pos.mpr ⟨x, (Set.Finite.mem_toFinset hfin).mpr hx⟩

/-! ### Transport to a common model space

TauCeti's global degree theory compares manifolds modelled on the same vector space, so we
rechart `G/T_K × T_K` along a linear identification of its model space with `𝔤`. -/

/-- A linear identification of the model space of `G/T_K × T_K` with `𝔤`. -/
def modelEquiv : (FlagManifold.E P × WeylBlock.torusModel P) ≃L[ℝ] P.group.E :=
  ContinuousLinearEquiv.ofFinrankEq (flagTorus_finrank P)

/-- The model of `G/T_K × T_K` with values in `𝔤`. -/
abbrev flagTorusModel' := (flagTorusModel P).transContinuousLinearEquiv (modelEquiv P)

local notation "JN'" => flagTorusModel' P

instance flagTorusModel'_boundaryless : (flagTorusModel' P).Boundaryless :=
  ⟨by
    rw [ModelWithCorners.transContinuousLinearEquiv_range, ModelWithCorners.range_eq_univ,
      Set.image_univ]
    exact (modelEquiv P).surjective.range_eq⟩

/-- The orientation `oN` read in the model `flagTorusModel'`. -/
def oN' : Manifold.Orientation JN' NN (Fin P.group.dim) :=
  (oN P).transContinuousLinearEquiv (modelEquiv P)

theorem id_smooth' : ContMDiff JN' JN ∞ (id : NN → NN) := by
  have h := (ContinuousLinearEquiv.toTransContinuousLinearEquiv JN NN (n := ∞)
    (modelEquiv P)).symm.contMDiff
  rw [ContinuousLinearEquiv.coe_toTransContinuousLinearEquiv_symm] at h
  exact h

theorem twistedWeyl_smooth' : ContMDiff JN' IG ∞ Psi :=
  (twistedWeyl_smooth P).comp (id_smooth' P)

theorem sign_eq' (x : NN) :
    Manifold.Orientation.orientationSign (oN' P) (oG P) Psi x =
      Manifold.Orientation.orientationSign (oN P) (oG P) Psi x := by
  have h := Manifold.Orientation.orientationSign_comp (o := oN' P) (o' := oN P) (o'' := oG P)
    (f := (id : NN → NN)) (g := Psi) (x := x)
    ((twistedWeyl_smooth P).mdifferentiable (by simp) _)
    ((id_smooth' P).mdifferentiable (by simp) _)
  have hs : Manifold.Orientation.orientationSign (oN' P) (oN P) (id : NN → NN) x = 1 :=
    Manifold.Orientation.orientationSign_of_isOrientationPreservingAt
      (Manifold.Orientation.isOrientationPreservingAt_id_transContinuousLinearEquiv_symm (oN P)
        (modelEquiv P) x)
  rw [hs, mul_one] at h
  exact h

theorem regularPoint_iff' (x : NN) : IsRegularPoint JN' IG Psi x ↔ IsRegularPoint JN IG Psi x := by
  rw [isRegularPoint_iff_isInvertible_mfderiv rfl,
    isRegularPoint_iff_isInvertible_mfderiv (flagTorus_finrank P), ← not_iff_not,
    ← Manifold.Orientation.orientationSign_eq_zero_iff (o := oN' P) (o' := oG P),
    ← Manifold.Orientation.orientationSign_eq_zero_iff (o := oN P) (o' := oG P), sign_eq']

theorem regularValue_iff' (y : P.group.G) :
    IsRegularValue JN' IG Psi y ↔ IsRegularValue JN IG Psi y := by
  rw [isRegularValue_iff, isRegularValue_iff]
  exact forall₂_congr fun x _ => regularPoint_iff' P x

theorem degreeAtRegularValue_eq' {y : P.group.G} (hy : IsRegularValue JN IG Psi y) :
    degreeAtRegularValue (oN' P) (oG P) Psi y = degreeAtRegularValue (oN P) (oG P) Psi y := by
  have hfin := hy.finite_preimage_of_isProperMap (flagTorus_finrank P) (twistedWeyl_proper P)
  rw [degreeAtRegularValue_eq_sum_of_finite hfin, degreeAtRegularValue_eq_sum_of_finite hfin]
  exact Finset.sum_congr rfl fun x _ => sign_eq' P x

theorem degree'_eq {y : P.group.G} (hy : IsRegularValue JN IG Psi y) :
    degree (oN' P) (oG P) Psi = degreeAtRegularValue (oN P) (oG P) Psi y :=
  (degree_eq_degreeAtRegularValue (oN' P) (oG P) (twistedWeyl_smooth' P) (twistedWeyl_proper P)
    ((regularValue_iff' P y).mpr hy)).trans (degreeAtRegularValue_eq' P hy)

theorem degree_eq' : degree (oN P) (oG P) Psi = degree (oN' P) (oG P) Psi := by
  obtain ⟨y, hy, -⟩ := exists_regularValue_mem_range P
  have h : ∃ y, IsRegularValue JN IG Psi y := ⟨y, hy⟩
  rw [degree_eq_degreeAtRegularValue_choose h, degree'_eq P h.choose_spec]

/-! ### The main results -/

/-- The degree of the twisted Weyl map is the signed count at any regular value. -/
theorem twistedWeyl_degree_eq {y : P.group.G} (hy : IsRegularValue JN IG Psi y) :
    degree (oN P) (oG P) Psi = degreeAtRegularValue (oN P) (oG P) Psi y :=
  (degree_eq' P).trans (degree'_eq P hy)

/-- **Twisted Weyl degree**: the twisted Weyl map has positive degree for the orientations `oN`, `oG`. -/
theorem twistedWeyl_degree_pos : 0 < degree (oN P) (oG P) Psi := by
  obtain ⟨y, hy, hr⟩ := exists_regularValue_mem_range P
  rw [twistedWeyl_degree_eq P hy]
  exact degreeAtRegularValue_pos P hy hr

/-- **Twisted Weyl degree**: the twisted Weyl map has nonzero degree. -/
theorem twistedWeyl_degree_ne_zero :
    ∃ (oN : Manifold.Orientation (flagTorusModel P) (Flag P × TK P) (Fin P.group.dim))
      (oG : Manifold.Orientation (model P.group.E) P.group.G (Fin P.group.dim)),
      degree oN oG (twistedWeylMap P).val ≠ 0 :=
  ⟨oN P, oG P, (twistedWeyl_degree_pos P).ne'⟩

/-- The degree formula for the twisted Weyl map: `∫ Ψ^* φ = deg Ψ · ∫ φ`. -/
theorem integral_mpullback_twistedWeyl {φ : RoughForm IG P.group.G ℝ P.group.dim}
    (hφ : IsSmoothForm IG ∞ φ) :
    integralTopForm (oN P) (mpullback JN IG Psi φ) =
      degree (oN P) (oG P) Psi * integralTopForm (oG P) φ := by
  have h1 := integralTopForm_mpullback_eq_degree_mul (oN' P) (oG P) (twistedWeyl_smooth' P)
    (twistedWeyl_proper P) hφ (isClosed_tsupport _).isCompact
  have h2 : mpullback JN' IG Psi φ = mpullback JN' JN (id : NN → NN) (mpullback JN IG Psi φ) :=
    mpullback_comp (f := (id : NN → NN)) (g := Psi) ((id_smooth' P).mdifferentiable (by simp))
      ((twistedWeyl_smooth P).mdifferentiable (by simp)) φ
  have h3 := Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    (f := (id : NN → NN)) (o := oN' P) (o' := oN P) Topology.IsOpenEmbedding.id
    (fun x => Manifold.Orientation.isOrientationPreservingAt_id_transContinuousLinearEquiv_symm
      (oN P) (modelEquiv P) x) (φ := mpullback JN IG Psi φ) (by simp)
  rw [degree_eq', ← h1, h2, h3]

/-- A top form on `G` with nonzero integral pulls back to a top form with nonzero integral. -/
theorem integral_mpullback_twistedWeyl_ne_zero {φ : RoughForm IG P.group.G ℝ P.group.dim}
    (hφ : IsSmoothForm IG ∞ φ) (h : integralTopForm (oG P) φ ≠ 0) :
    integralTopForm (oN P) (mpullback JN IG Psi φ) ≠ 0 := by
  rw [integral_mpullback_twistedWeyl P hφ]
  exact mul_ne_zero (Int.cast_ne_zero.mpr (twistedWeyl_degree_pos P).ne') h

end CartanDetection
