module
public import CartanDetection.Lib.SpinTransport
public import CartanDetection.Lib.Cohomology
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.AdjointInvariant
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Curvature
public import CartanDetection.Lib.CasimirTransport
public import CartanDetection.Lib.IsotropyToral
public import CartanDetection.Lib.TangentExp

/-! The scalar curvature of the symmetric space at the base point in terms of the
presentation: the projection is a Riemannian submersion for the left-invariant metric,
its vertical space is 𝔨 everywhere, and O'Neill's formula gives ∑ ‖[bᵢ,bⱼ]‖². -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff InnerProductSpace
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

/-- The differential of h ↦ π(g h) at the identity. -/
def projD (g : P.group.G) : P.group.E →L[ℝ] TangentSpace (model X.E) (P.proj (g * 1)) :=
  mfderiv (model P.group.E) (model X.E) (fun h => P.proj (g * h)) 1

theorem dsigma_dsigma (x : P.group.E) : dsigma P (dsigma P x) = x := by
  rw [dsigma_apply, dsigma_apply]
  have hfun : (P.sigma : P.group.G → P.group.G) ∘ P.sigma = id := funext P.invol
  have hc := mfderiv_comp_apply_of_eq (I := model P.group.E) (I' := model P.group.E)
    (I'' := model P.group.E) (g := (P.sigma : P.group.G → P.group.G)) (1 : P.group.G)
    (P.sigmaSmooth.mdifferentiable (by simp) _) (P.sigmaSmooth.mdifferentiable (by simp) _)
    (map_one _) x
  rw [hfun, mfderiv_id] at hc
  exact hc.symm

theorem fixed_add_tangent (x : P.group.E) : ∃ a ∈ sigmaEigenspace P 1, ∃ b ∈ sigmaEigenspace P (-1),
    x = a + b := by
  refine ⟨(2 : ℝ)⁻¹ • (x + dsigma P x), ?_, (2 : ℝ)⁻¹ • (x - dsigma P x), ?_, ?_⟩
  · rw [mem_sigmaEigenspace_one, map_smul, map_add, dsigma_dsigma, add_comm]
  · rw [mem_sigmaEigenspace_neg, map_smul, map_sub, dsigma_dsigma, ← smul_neg, neg_sub]
  · module

theorem metric_fixed_tangent (a b : P.group.E) (ha : a ∈ sigmaEigenspace P 1)
    (hb : b ∈ sigmaEigenspace P (-1)) : P.B a b = 0 := by
  rw [mem_sigmaEigenspace_one] at ha
  rw [mem_sigmaEigenspace_neg] at hb
  have h := P.sigmaInvariant a b
  change P.B (mfderiv (model P.group.E) (model P.group.E) P.sigma 1 a)
    (mfderiv (model P.group.E) (model P.group.E) P.sigma 1 b) = P.B a b at h
  rw [← dsigma_apply, ← dsigma_apply, ha, hb] at h
  have h2 : P.B a (-b) = -P.B a b := (P.B a).map_neg b
  rw [h2] at h
  linarith

/-- Vectors of 𝔨 are vertical at every point. -/
theorem projD_fixed (g : P.group.G) (v : P.group.E) (hv : v ∈ sigmaEigenspace P 1) :
    projD P g v = 0 := by
  let γ (t : ℝ) : P.group.G := mulInvariantExp (I := model P.group.E) (G := P.group.G) (t • v)
  have hγ : ContMDiff (model ℝ) (model P.group.E) ∞ γ := contMDiff_mulInvariantExp_smul v
  have h0 : γ 0 = 1 := by simp only [γ, zero_smul]; exact mulInvariantExp_zero
  have hd : (mfderiv (model ℝ) (model P.group.E) γ 0 1 : P.group.E) = v :=
    (DFunLike.congr_fun (hasMFDerivAt_mulInvariantExp_smul_zero
      (I := model P.group.E) (G := P.group.G) v).mfderiv 1).trans (one_smul ℝ v)
  have hfix (t : ℝ) : P.sigma (γ t) = γ t := by
    refine (map_tangentExp P.group (sigmaMorphism P) (t • v)).trans
      (congrArg (fun u : P.group.E => mulInvariantExp (I := model P.group.E) (G := P.group.G) u) ?_)
    have hv' := (mem_sigmaEigenspace_one P v).mp hv
    rw [dsigma_apply] at hv'
    exact ((mfderiv (model P.group.E) (model P.group.E) (sigmaMorphism P) 1).map_smul t v).trans
      (congrArg (t • ·) hv')
  have hconst : (fun h => P.proj (g * h)) ∘ γ = fun _ => P.proj g := by
    funext t
    change P.proj (g * γ t) = P.proj g
    apply (P.fiber _ _).mpr
    rw [mul_inv_rev, inv_mul_cancel_right, map_inv, hfix]
  have hsm : ContMDiff (model P.group.E) (model X.E) ∞ (fun h => P.proj (g * h)) :=
    P.projSmooth.comp (contMDiff_const.mul contMDiff_id)
  have hc := mfderiv_comp_apply_of_eq (I := model ℝ) (I' := model P.group.E) (I'' := model X.E)
    (g := fun h => P.proj (g * h)) (f := γ) (0 : ℝ)
    (hsm.mdifferentiable (by simp) _) (hγ.mdifferentiable (by simp) _) h0 (1 : ℝ)
  rw [hconst, mfderiv_const] at hc
  exact (congrArg (projD P g) hd).symm.trans hc.symm

theorem cartanMap_smooth : ContMDiff (model X.E) (model P.group.E) ∞ (cartanMap P).val := by
  refine (P.projection_submersion.contMDiff_comp_iff P.onto le_rfl).mp ?_
  have he : (cartanMap P).val ∘ P.proj = fun g => g * (P.sigma g)⁻¹ := funext (cartanMap P).prop
  rw [he]
  exact contMDiff_id.mul P.sigmaSmooth.inv

/-- Linearize g ↦ g σ(g)⁻¹ at the identity. -/
theorem cartan_derivative (v : P.group.E) :
    mfderiv (model P.group.E) (model P.group.E) (fun g : P.group.G => g * (P.sigma g)⁻¹) 1 v =
      v - dsigma P v := by
  let I := model P.group.E
  let y (g : P.group.G) := (P.sigma g)⁻¹
  have hf := P.sigmaSmooth.mdifferentiable (by simp)
  have hy : MDifferentiable I I y := (P.sigmaSmooth.inv).mdifferentiable (by simp)
  have hd : mfderiv I I y 1 v = -(dsigma P v) := by
    rw [dsigma_apply]
    exact (mfderiv_comp_apply_of_eq (g := Inv.inv) (1 : P.group.G)
      ((contMDiff_inv I 1).mdifferentiable (by simp) _) (hf 1) (map_one P.sigma) v).trans
      (GroupLieAlgebra.mfderiv_inv_one_apply _)
  have hpair := mfderiv_prodMk (mdifferentiableAt_id (I := I) (x := (1 : P.group.G))) (hy 1)
  have hbase : (id (1 : P.group.G), y 1) = (1, 1) := by simp [y]
  have h := mfderiv_comp_apply_of_eq (I := I) (I' := I.prod I) (I'' := I)
    (g := fun p : P.group.G × P.group.G => p.1 * p.2) 1
    ((contMDiff_mul I ∞).mdifferentiable (by simp) _) ((mdifferentiableAt_id.prodMk (hy 1))) hbase v
  refine h.trans ?_
  rw [hpair]
  have he : (mfderiv I I id (1 : P.group.G) v : P.group.E) = v := by rw [mfderiv_id]; rfl
  exact (mfderiv_mul_apply_one (I := I) (G := P.group.G) _ _).trans
    ((congrArg₂ (fun a b : P.group.E => a + b) he hd).trans (sub_eq_add_neg ..).symm)

/-- Vectors of 𝔭 are never vertical. -/
theorem projD_tangent_injective (g : P.group.G) (v : P.group.E) (hv : v ∈ sigmaEigenspace P (-1))
    (h : projD P g v = 0) : v = 0 := by
  let I := model P.group.E
  let Ψ (y : X.M) : P.group.G := g⁻¹ * (cartanMap P).val y * P.sigma g
  have hΨ : ContMDiff (model X.E) I ∞ Ψ := (contMDiff_const.mul (cartanMap_smooth P)).mul contMDiff_const
  have hsm : ContMDiff I (model X.E) ∞ (fun h => P.proj (g * h)) :=
    P.projSmooth.comp (contMDiff_const.mul contMDiff_id)
  have hcomp : Ψ ∘ (fun h => P.proj (g * h)) = fun h => h * (P.sigma h)⁻¹ := by
    funext h
    change g⁻¹ * (cartanMap P).val (P.proj (g * h)) * P.sigma g = _
    rw [(cartanMap P).prop, map_mul, mul_inv_rev]
    group
  have hc := mfderiv_comp_apply_of_eq (I := I) (I' := model X.E) (I'' := I)
    (g := Ψ) (f := fun h => P.proj (g * h)) (1 : P.group.G)
    (hΨ.mdifferentiable (by simp) _) (hsm.mdifferentiable (by simp) _) rfl v
  rw [hcomp, cartan_derivative] at hc
  have h' : mfderiv I (model X.E) (fun h => P.proj (g * h)) 1 v = 0 := h
  rw [h', map_zero, (mem_sigmaEigenspace_neg P v).mp hv, sub_neg_eq_add] at hc
  have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; exact hc
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem projD_eq_zero_iff (g : P.group.G) (x : P.group.E) :
    projD P g x = 0 ↔ x ∈ sigmaEigenspace P 1 := by
  refine ⟨fun h => ?_, projD_fixed P g x⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := fixed_add_tangent P x
  rw [map_add, projD_fixed P g a ha, zero_add] at h
  rw [projD_tangent_injective P g b hb h, add_zero]
  exact ha

section Metric
open Bundle CovariantDerivative

/-- The presentation metric as a continuous bilinear map on the Lie algebra. -/
def metricCLM : TangentSpace (model P.group.E) (1 : P.group.G) →L[ℝ]
    TangentSpace (model P.group.E) (1 : P.group.G) →L[ℝ] ℝ :=
  (metricForm P).toContinuousBilinearMap

theorem metricCLM_apply (v w : P.group.E) : metricCLM P v w = P.B v w := rfl

/-- The left-invariant Riemannian metric on G extending the presentation metric. -/
@[reducible] def groupMetric : ContMDiffRiemannianMetric (model P.group.E) ∞ P.group.E
    (fun x : P.group.G => TangentSpace (model P.group.E) x) :=
  leftInvariantMetric (m := ∞) (n := ∞) (by simp) (metricCLM P) (fun v w => P.symmB v w)
    (fun v hv => P.posB v hv)

@[reducible] def groupBundle : RiemannianBundle (fun x : P.group.G => TangentSpace (model P.group.E) x) :=
  ⟨(groupMetric P).toRiemannianMetric⟩

local instance : RiemannianBundle (fun x : P.group.G => TangentSpace (model P.group.E) x) :=
  groupBundle P

theorem groupInner_one (a c : P.group.E) :
    inner ℝ (show TangentSpace (model P.group.E) (1 : P.group.G) from a)
      (show TangentSpace (model P.group.E) (1 : P.group.G) from c) = P.B a c := by
  have h3 := leftInvariantMetric_inner_one (I := model P.group.E) (G := P.group.G) (m := ∞) (n := ∞)
    (by simp) (metricCLM P) (fun v w => P.symmB v w) (fun v hv => P.posB v hv)
  exact DFunLike.congr_fun (DFunLike.congr_fun h3 a) c

theorem groupInner_invariant (g : P.group.G) (a c : P.group.E) :
    inner ℝ (mulInvariantVectorField (I := model P.group.E) a g)
      (mulInvariantVectorField (I := model P.group.E) c g) = P.B a c :=
  (inner_mulInvariantVectorField_leftInvariantMetric (I := model P.group.E) (m := ∞) (n := ∞)
    (by simp) (metricCLM P) (fun v w => P.symmB v w) (fun v hv => P.posB v hv) g a c).trans
    (groupInner_one P a c)

/-- Chain rule for the projection along a left-invariant vector. -/
theorem mfderiv_proj_invariant (g : P.group.G) (a : P.group.E) :
    mfderiv (model P.group.E) (model X.E) P.proj g
      (mulInvariantVectorField (I := model P.group.E) a g) = projD P g a := by
  have hl : ContMDiff (model P.group.E) (model P.group.E) ∞ (fun h : P.group.G => g * h) :=
    contMDiff_const.mul contMDiff_id
  have h := mfderiv_comp_apply_of_eq (I := model P.group.E) (I' := model P.group.E)
    (I'' := model X.E) (g := P.proj) (f := fun h : P.group.G => g * h) (1 : P.group.G)
    (P.projSmooth.mdifferentiable (by simp) _) (hl.mdifferentiable (by simp) _) (mul_one g) a
  exact h.symm

theorem mem_ker_proj_iff (g : P.group.G) (a : P.group.E) :
    mulInvariantVectorField (I := model P.group.E) a g ∈
      (mfderiv (model P.group.E) (model X.E) P.proj g).ker ↔ a ∈ sigmaEigenspace P 1 := by
  rw [LinearMap.mem_ker]
  change mfderiv (model P.group.E) (model X.E) P.proj g _ = 0 ↔ _
  rw [mfderiv_proj_invariant]
  exact projD_eq_zero_iff P g a

/-- The left-invariant translate of 𝔭 is the horizontal space. -/
theorem mem_horizontal_iff (g : P.group.G) (a : P.group.E) :
    mulInvariantVectorField (I := model P.group.E) a g ∈
      (mfderiv (model P.group.E) (model X.E) P.proj g).kerᗮ ↔ a ∈ sigmaEigenspace P (-1) := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    obtain ⟨k, hk, p, hp, rfl⟩ := fixed_add_tangent P a
    have h1 := (groupInner_invariant P g k (k + p)).symm.trans (h _ ((mem_ker_proj_iff P g k).mpr hk))
    have h2 : metricForm P k (k + p) = metricForm P k k + metricForm P k p := (metricForm P k).map_add k p
    have h3 : metricForm P k p = 0 := metric_fixed_tangent P k p hk hp
    have h4 : metricForm P k k = 0 := by
      have : metricForm P k (k + p) = 0 := h1
      rw [h2, h3, add_zero] at this
      exact this
    have hk0 : k = 0 := by
      by_contra hne
      exact (P.posB k hne).ne' h4
    rw [hk0, zero_add]
    exact hp
  · intro ha u hu
    obtain ⟨w, rfl⟩ := exists_mulInvariantVectorField_eq (I := model P.group.E) u
    exact (groupInner_invariant P g w a).trans
      (metric_fixed_tangent P w a ((mem_ker_proj_iff P g w).mp hu) ha)

omit P in
/-- The fibre inner product only depends on the base point. -/
theorem inner_base (y y' : X.M) (hy : y = y') (v w : X.E) :
    inner ℝ (show TangentSpace (model X.E) y from v) (show TangentSpace (model X.E) y from w) =
      inner ℝ (show TangentSpace (model X.E) y' from v) (show TangentSpace (model X.E) y' from w) := by
  subst hy; rfl

theorem projD_inner (g : P.group.G) (a c : P.group.E) (ha : a ∈ sigmaEigenspace P (-1))
    (hc : c ∈ sigmaEigenspace P (-1)) : inner ℝ (projD P g a) (projD P g c) = P.B a c := by
  have orth (x : P.group.E) (hx : x ∈ sigmaEigenspace P (-1)) :
      ∀ u, projD P g u = 0 → P.B x u = 0 := fun u hu =>
    (P.symmB x u).trans (metric_fixed_tangent P u x ((projD_eq_zero_iff P g u).mp hu) hx)
  exact ((P.horizontalIsometry g).2 a c (orth a ha) (orth c hc)).symm

/-- The projection is a Riemannian submersion for the left-invariant metric. -/
theorem proj_riemannianSubmersion :
    IsRiemannianSubmersion (model P.group.E) (model X.E) P.proj where
  isSubmersion := P.projection_submersion
  norm_mfderiv := by
    intro g v hv
    obtain ⟨a, rfl⟩ := exists_mulInvariantVectorField_eq (I := model P.group.E) v
    have ha := (mem_horizontal_iff P g a).mp hv
    have h1 : ‖mfderiv (model P.group.E) (model X.E) P.proj g
        (mulInvariantVectorField (I := model P.group.E) a g)‖ ^ 2 = P.B a a := by
      rw [← real_inner_self_eq_norm_sq]
      have e1 := congrArg (fun w : TangentSpace (model X.E) (P.proj g) => inner ℝ w w)
        (mfderiv_proj_invariant P g a)
      exact e1.trans ((inner_base (P.proj g) (P.proj (g * 1)) (congrArg P.proj (mul_one g).symm) _ _).trans
        (projD_inner P g a a ha ha))
    have h2 : ‖mulInvariantVectorField (I := model P.group.E) a g‖ ^ 2 = P.B a a := by
      rw [← real_inner_self_eq_norm_sq]; exact groupInner_invariant P g a a
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

theorem metricCLM_ad (g : P.group.G) (a c : TangentSpace (model P.group.E) (1 : P.group.G)) :
    metricCLM P (adjointContinuousLinearMap (I := model P.group.E) g a)
      (adjointContinuousLinearMap (I := model P.group.E) g c) = metricCLM P a c := by
  have e (v : TangentSpace (model P.group.E) (1 : P.group.G)) :
      adjointContinuousLinearMap (I := model P.group.E) g v =
        mfderiv (model P.group.E) (model P.group.E) (fun x => g * x * g⁻¹) 1 v :=
    adjoint_eq_conj P.group g v
  exact (congrArg₂ (fun x y : TangentSpace (model P.group.E) (1 : P.group.G) => P.B x y) (e a) (e c)).trans
    (P.adInvariant g a c)

theorem groupInner_one' (a c : TangentSpace (model P.group.E) (1 : P.group.G)) :
    inner ℝ a c = P.B a c := groupInner_one P a c

theorem groupNorm_sq (a : TangentSpace (model P.group.E) (1 : P.group.G)) : ‖a‖ ^ 2 = P.B a a := by
  rw [← real_inner_self_eq_norm_sq]; exact groupInner_one' P a a

/-- Sectional term of the bi-invariant metric at the identity. -/
theorem group_riemann (a c : TangentSpace (model P.group.E) (1 : P.group.G)) :
    (leviCivitaConnection (model P.group.E) P.group.G).riemannCurvatureTensor 1 a c c a =
      (4 : ℝ)⁻¹ * P.B (groupBracket P.group a c) (groupBracket P.group a c) := by
  have h0 := (leviCivitaConnection (model P.group.E) P.group.G).riemannCurvatureTensor_apply 1 a c c a
  refine h0.trans ?_
  have hcurv := ContinuousLinearMap.curvatureTensor_leftInvariantMetric_one (I := model P.group.E)
    (G := P.group.G) (metricCLM P) (fun v w => P.symmB v w) (fun v hv => P.posB v hv)
    (metricCLM_ad P) a c c
  have h1 := congrArg (fun w : TangentSpace (model P.group.E) (1 : P.group.G) => inner ℝ w a) hcurv
  refine h1.trans ?_
  refine (groupInner_one' P _ a).trans ?_
  have h3 : P.B (groupBracket P.group (groupBracket P.group a c) c) a =
      -P.B (groupBracket P.group a c) (groupBracket P.group a c) := by
    refine (metric_bracket P (groupBracket P.group a c) c a).trans ?_
    exact (congrArg (fun w : P.group.E => metricForm P (groupBracket P.group a c) w)
      (groupBracket_skew P c a)).trans ((metricForm P _).map_neg _)
  have h4 : P.B (-(4 : ℝ)⁻¹ • groupBracket P.group (groupBracket P.group a c) c) a =
      -(4 : ℝ)⁻¹ * P.B (groupBracket P.group (groupBracket P.group a c) c) a :=
    LinearMap.map_smul₂ (metricForm P) _ _ _
  refine h4.trans ?_
  rw [h3]
  ring

theorem horizontal_one (a : TangentSpace (model P.group.E) (1 : P.group.G))
    (ha : a ∈ sigmaEigenspace P (-1)) :
    a ∈ (mfderiv (model P.group.E) (model X.E) P.proj 1).kerᗮ := by
  have h := (mem_horizontal_iff P 1 a).mpr ha
  rwa [mulInvariantVectorField_one] at h

theorem vertical_one (a : TangentSpace (model P.group.E) (1 : P.group.G))
    (ha : a ∈ sigmaEigenspace P 1) :
    a ∈ (mfderiv (model P.group.E) (model X.E) P.proj 1).ker := by
  have h := (mem_ker_proj_iff P 1 a).mpr ha
  rwa [mulInvariantVectorField_one] at h

/-- O'Neill's tensor on 𝔭 at the identity is half the bracket. -/
theorem oneill_tangent (a c : TangentSpace (model P.group.E) (1 : P.group.G))
    (ha : a ∈ sigmaEigenspace P (-1)) (hc : c ∈ sigmaEigenspace P (-1)) :
    (proj_riemannianSubmersion P).oneillA 1 a c =
      (show TangentSpace (model P.group.E) (1 : P.group.G) from
        (2 : ℝ)⁻¹ • groupBracket P.group a c) := by
  let h := proj_riemannianSubmersion P
  let Y := mulInvariantVectorField (I := model P.group.E) (G := P.group.G) c
  have hY := mdifferentiableAt_mulInvariantVectorField (I := model P.group.E) (G := P.group.G) c
    (g := (1 : P.group.G))
  have hYh : ∀ᶠ y in nhds (1 : P.group.G), Y y ∈ (mfderiv (model P.group.E) (model X.E) P.proj y).kerᗮ :=
    .of_forall fun y => (mem_horizontal_iff P y c).mpr hc
  have e := h.oneillA_apply_of_eventually_mem_orthogonal_ker hY hYh a
  rw [mulInvariantVectorField_one c,
    Submodule.starProjection_eq_self_iff.mpr (horizontal_one P a ha)] at e
  have hlc := ContinuousLinearMap.leviCivitaConnection_leftInvariantMetric_mulInvariantVectorField
    (I := model P.group.E) (G := P.group.G) (metricCLM P) (fun v w => P.symmB v w)
    (fun v hv => P.posB v hv) (metricCLM_ad P) a c 1
  rw [mulInvariantVectorField_one, mulInvariantVectorField_one] at hlc
  rw [e]
  have hv : (show TangentSpace (model P.group.E) (1 : P.group.G) from
      (2 : ℝ)⁻¹ • groupBracket P.group a c) ∈ (mfderiv (model P.group.E) (model X.E) P.proj 1).ker :=
    vertical_one P _ ((sigmaEigenspace P 1).smul_mem _ (bracket_tangent_tangent P a c ha hc))
  exact (congrArg _ hlc).trans (Submodule.starProjection_eq_self_iff.mpr hv)

/-- **Scalar curvature of the symmetric space at the base point**: for any orthonormal
basis of 𝔭 it is ∑ ‖[bᵢ,bⱼ]‖² in the presentation metric. -/
theorem scalarCurvature_eq_bracket {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → P.group.E)
    (hbm : ∀ i, b i ∈ sigmaEigenspace P (-1))
    (hon : ∀ i j, P.B (b i) (b j) = if i = j then 1 else 0)
    (hspan : sigmaEigenspace P (-1) ≤ Submodule.span ℝ (Set.range b)) :
    scalarCurvature X (P.proj 1) =
      ∑ i, ∑ j, P.B (groupBracket P.group (b i) (b j)) (groupBracket P.group (b i) (b j)) := by
  have h := proj_riemannianSubmersion P
  let β (i : ι) : TangentSpace (model P.group.E) (1 : P.group.G) := b i
  have hβh (i : ι) : β i ∈ (mfderiv (model P.group.E) (model X.E) P.proj 1).kerᗮ :=
    horizontal_one P (β i) (hbm i)
  let f (i : ι) : TangentSpace (model X.E) (P.proj 1) :=
    mfderiv (model P.group.E) (model X.E) P.proj 1 (β i)
  have hf_inner (i j : ι) : inner ℝ (f i) (f j) = if i = j then 1 else 0 := by
    have h1 := (h.horizontalLift 1).inner_map_map (f i) (f j)
    rw [h.horizontalLift_mfderiv_of_mem 1 (hβh i), h.horizontalLift_mfderiv_of_mem 1 (hβh j)] at h1
    exact h1.symm.trans ((groupInner_one' P (β i) (β j)).trans (hon i j))
  have hon' : Orthonormal ℝ f := orthonormal_iff_ite.mpr hf_inner
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro y _
    obtain ⟨u, rfl⟩ := P.projection_submersion.surjective_mfderiv (by simp) 1 y
    obtain ⟨k, hk, p, hp, rfl⟩ := fixed_add_tangent P u
    let D : P.group.E →L[ℝ] TangentSpace (model X.E) (P.proj 1) :=
      mfderiv (model P.group.E) (model X.E) P.proj 1
    have hk0 : D k = 0 := vertical_one P k hk
    change D (k + p) ∈ _
    rw [D.map_add, hk0, zero_add]
    have hmap : (Submodule.span ℝ (Set.range b)).map D.toLinearMap ≤ Submodule.span ℝ (Set.range f) := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    exact hmap ⟨p, hspan hp, rfl⟩
  let bX := OrthonormalBasis.mk hon' hsp
  have hbX (i : ι) : bX i = f i := by rw [OrthonormalBasis.coe_mk]
  have hlift (i : ι) : h.horizontalLift 1 (bX i) = β i := by
    rw [hbX]; exact h.horizontalLift_mfderiv_of_mem 1 (hβh i)
  have hmain := h.scalarCurvature_eq_sum_horizontalLift (x := (1 : P.group.G)) bX
  simp only [hlift] at hmain
  refine hmain.trans ?_
  have hR (i j : ι) := group_riemann P (β i) (β j)
  have hA (i j : ι) : ‖h.oneillA 1 (β i) (β j)‖ ^ 2 =
      (4 : ℝ)⁻¹ * P.B (groupBracket P.group (b i) (b j)) (groupBracket P.group (b i) (b j)) := by
    rw [oneill_tangent P (β i) (β j) (hbm i) (hbm j)]
    refine (groupNorm_sq P _).trans ?_
    have e1 : P.B ((2 : ℝ)⁻¹ • groupBracket P.group (b i) (b j)) ((2 : ℝ)⁻¹ • groupBracket P.group (b i) (b j)) =
        (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * P.B (groupBracket P.group (b i) (b j)) (groupBracket P.group (b i) (b j))) :=
      (LinearMap.map_smul₂ (metricForm P) _ _ _).trans
        (congrArg ((2 : ℝ)⁻¹ * ·) ((metricForm P _).map_smul _ _))
    refine e1.trans ?_
    ring
  simp only [hR, hA]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (4 : ℝ)⁻¹ * P.B (groupBracket P.group (b j) (b i)) (groupBracket P.group (b j) (b i)) +
    3 * ((4 : ℝ)⁻¹ * P.B (groupBracket P.group (b j) (b i)) (groupBracket P.group (b j) (b i))) = _
  ring

end Metric

end CartanDetection
