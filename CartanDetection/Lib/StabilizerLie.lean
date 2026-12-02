module
public import CartanDetection.Lib.IsometryOrbit
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import CartanDetection.Lib.SmoothReflection

/-! Construct the isotropy group of the isometric action as a matrix Lie group.
An isometry fixing p is determined by its derivative, since exp_p is onto.
For continuity in the group variable use exp and log on one normal ball;
smoothness of the action in this variable is not assumed. -/
@[expose] public section
noncomputable section
open Manifold Bundle Set TauCeti.Manifold
open scoped ContDiff Manifold Topology
namespace CartanDetection.SymmetricSpace
variable (X : SymmetricSpace) (p : X.M)

abbrev V := TangentSpace (model X.E) p
abbrev Op := V X p →L[ℝ] V X p

def stabilizerEnd : X.isomStabilizer p →* Op X p where
  toFun k := (mfderiv (model X.E) (model X.E) k.val.val p).toLinearMap.toContinuousLinearMap
  map_one' := by
    ext v
    change mfderiv (model X.E) (model X.E) id p v = v
    rw [mfderiv_id]; rfl
  map_mul' a b := by
    ext v
    change mfderiv (model X.E) (model X.E) (a.val.val ∘ b.val.val) p v = _
    exact mfderiv_comp_apply_of_eq _ (a.val.val.isometry.contMDiff.mdifferentiable (by simp) p)
      (b.val.val.isometry.contMDiff.mdifferentiable (by simp) p) b.prop v

theorem stabilizerEnd_exp (k : X.isomStabilizer p) (v : V X p) :
    riemannianExp (model X.E) X.M p (X.stabilizerEnd p k v) =
      k.val.val (riemannianExp (model X.E) X.M p v) := by
  let I := model X.E
  let g := k.val.val
  let Φ := g.toRiemannianIsometry I I
  have he := Φ.riemannianExp_mfderiv p v
  have hf : (Φ : X.M → X.M) = g := IsometryEquiv.coe_toRiemannianIsometry _
  have hbase (q : X.M) (hq : q = p) (w : X.E) :
      riemannianExp I X.M p w = riemannianExp I X.M q w := hq ▸ rfl
  refine (hbase (g p) k.prop _).trans ?_
  exact (congrArg (fun f : X.M → X.M => riemannianExp I X.M (f p) (mfderiv I I f p v)) hf).symm.trans
    (he.trans (congrFun hf _))

theorem stabilizerEnd_norm (k : X.isomStabilizer p) (v : V X p) : ‖X.stabilizerEnd p k v‖ = ‖v‖ := by
  let I := model X.E
  let g := k.val.val
  let Φ := g.toRiemannianIsometry I I
  have hf : (Φ : X.M → X.M) = g := IsometryEquiv.coe_toRiemannianIsometry _
  have hbase (q : X.M) (hq : q = p) (w : X.E) :
      ‖(show TangentSpace I p from w)‖ = ‖(show TangentSpace I q from w)‖ := hq ▸ rfl
  refine (hbase (g p) k.prop _).trans ?_
  exact (congrArg (fun f : X.M → X.M => ‖mfderiv I I f p v‖) hf).symm.trans (Φ.norm_mfderiv p v)

theorem stabilizerEnd_injective : Function.Injective (X.stabilizerEnd p) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  ext q
  obtain ⟨v,rfl⟩ := surjective_riemannianExp_of_compactSpace (I := model X.E) p q
  rw [← stabilizerEnd_exp, ← stabilizerEnd_exp, h]

theorem continuous_stabilizerEnd : Continuous (X.stabilizerEnd p) := by
  let I := model X.E
  obtain ⟨r, hr, hN⟩ := exists_isNormalDomain_ball (I := I) p
  apply continuous_clm_apply.mpr
  intro v
  let c := r / (‖v‖ + 1)
  have hc : 0 < c := div_pos hr (by positivity)
  have hb : c • v ∈ Metric.ball (0 : V X p) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
    dsimp [c]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  let exp := riemannianExp I X.M p
  let log := riemannianLog I X.M p (Metric.ball 0 r)
  let q := exp (c • v)
  have hm (k : X.isomStabilizer p) : X.stabilizerEnd p k (c • v) ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right, stabilizerEnd_norm] using hb
  have he (k : X.isomStabilizer p) : k.val.val q ∈ exp '' Metric.ball 0 r :=
    ⟨_,hm k,X.stabilizerEnd_exp p k _⟩
  have hq : Continuous fun k : X.isomStabilizer p => k.val.val q :=
    ((IsometryEquiv.continuous_iff.mp continuous_id) q).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hl : Continuous fun k : X.isomStabilizer p => log (k.val.val q) :=
    hN.continuousOn_riemannianLog.comp_continuous hq he
  apply (hl.const_smul c⁻¹).congr
  intro k
  have hid : log (k.val.val q) = X.stabilizerEnd p k (c • v) :=
    (congrArg log (X.stabilizerEnd_exp p k _).symm).trans (hN.riemannianLog_riemannianExp (hm k))
  simp [hid, hc.ne']

def stabilizerMatrix : X.isomStabilizer p →* (Op X p)ˣ := (X.stabilizerEnd p).toHomUnits

theorem continuous_stabilizerMatrix : Continuous (X.stabilizerMatrix p) :=
  Units.continuous_iff.mpr ⟨X.continuous_stabilizerEnd p,
    (X.continuous_stabilizerEnd p).comp continuous_inv⟩

abbrev matrixRange := (X.stabilizerMatrix p).range
theorem matrixRange_closed : IsClosed (X.matrixRange p : Set (Op X p)ˣ) :=
  (isCompact_range (X.continuous_stabilizerMatrix p)).isClosed

local instance : CompleteSpace (V X p) := FiniteDimensional.completeSpace ℝ _
local instance : ChartedSpace (Op X p) (Op X p)ˣ := Units.instChartedSpace (R := Op X p)

private theorem unitsLie (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    LieGroup (model R) ∞ Rˣ := inferInstance

local instance : LieGroup (model (Op X p)) ∞ (Op X p)ˣ := unitsLie (Op X p)
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

abbrev stabilizerLieModel := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := model (Op X p)) (X.matrixRange p)).toSubmodule

private theorem locallyPathConnected_model (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    LocallyPathConnectedSpace F := inferInstance

instance stabilizerLieModel_locallyPathConnected : LocallyPathConnectedSpace (X.stabilizerLieModel p) :=
  locallyPathConnected_model (X.stabilizerLieModel p)

theorem stabilizerLocalHomeomorph : IsLocalHomeomorph (X.stabilizerMatrix p).rangeRestrict := by
  have hi : Function.Injective (X.stabilizerMatrix p).rangeRestrict := fun a b h =>
    X.stabilizerEnd_injective p (congrArg (fun k : X.matrixRange p => k.val.val) h)
  have hc : Continuous (X.stabilizerMatrix p).rangeRestrict := (X.continuous_stabilizerMatrix p).subtype_mk _
  exact (isHomeomorph_iff_continuous_bijective.mpr
    ⟨hc, hi, (X.stabilizerMatrix p).rangeRestrict_surjective⟩).isOpenEmbedding.isLocalHomeomorph

@[instance_reducible] def stabilizerCharts : ChartedSpace (X.stabilizerLieModel p) (X.isomStabilizer p) := by
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := model (Op X p)) (X.matrixRange_closed p)
  let := d.chartedSpace
  exact (X.stabilizerLocalHomeomorph p).chartedSpaceComap

theorem stabilizerLieGroup :
    letI := X.stabilizerCharts p
    LieGroup (model (X.stabilizerLieModel p)) ∞ (X.isomStabilizer p) := by
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := model (Op X p)) (X.matrixRange_closed p)
  let := d.chartedSpace
  let := d.lieGroup
  exact (X.stabilizerLocalHomeomorph p).lieGroup_chartedSpaceComap (X.stabilizerMatrix p).rangeRestrict.map_mul

attribute [local instance] stabilizerCharts stabilizerLieGroup

theorem contMDiff_stabilizerEnd : ContMDiff (model (X.stabilizerLieModel p)) (model (Op X p)) ∞
    (X.stabilizerEnd p) := by
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := model (Op X p)) (X.matrixRange_closed p)
  let := d.chartedSpace
  exact (Units.contMDiff_val (𝕜 := ℝ) (R := Op X p)).comp <| d.contMDiff_subtypeVal.comp
    ((X.stabilizerLocalHomeomorph p).contMDiff_chartedSpaceComap (I := model (X.stabilizerLieModel p)))

/-- Smoothness of the action by the stabilizer. Near p this is the linear action
in exponential coordinates. Near any q reflect a neighbourhood of q to one of p. -/
theorem contMDiff_stabilizer_apply : ContMDiff ((model (X.stabilizerLieModel p)).prod (model X.E))
    (model X.E) ∞ (fun z : X.isomStabilizer p × X.M => z.1.val.val z.2) := by
  let I := model X.E
  let J := model (X.stabilizerLieModel p)
  let exp := riemannianExp I X.M p
  have he : ContMDiff (model (V X p)) I ∞ exp := by
    have h := contMDiffOn_riemannianExp (I := I) p
    rwa [expDomain_eq_univ_of_compactSpace, contMDiffOn_univ] at h
  have heval (q : X.M) : ContMDiff J I ∞ (fun k : X.isomStabilizer p => k.val.val q) := by
    obtain ⟨v,rfl⟩ := surjective_riemannianExp_of_compactSpace (I := I) p q
    exact (he.comp ((X.contMDiff_stabilizerEnd p).clm_apply contMDiff_const)).congr
      (fun k => (X.stabilizerEnd_exp p k v).symm)
  obtain ⟨r, _, hN⟩ := exists_isNormalDomain_ball (I := I) p
  let log := riemannianLog I X.M p (Metric.ball 0 r)
  have hl : ContMDiffAt I (model (V X p)) ∞ log p :=
    hN.contMDiffOn_riemannianLog.contMDiffAt (hN.isOpen_image.mem_nhds hN.self_mem_image)
  intro ⟨k,q⟩
  obtain ⟨m,hm⟩ := X.exists_reflection_apply_eq q p
  let L (z : X.isomStabilizer p × X.M) := log (X.reflection m z.2)
  have hL : ContMDiffAt (J.prod I) (model (V X p)) ∞ L (k,q) := by
    have hlog : ContMDiffAt I (model (V X p)) ∞ log (X.reflection m q) := hm ▸ hl
    exact hlog.comp (k,q) (((X.symmetry m).choose_spec.1.comp contMDiff_snd).contMDiffAt)
  have hA := ((X.contMDiff_stabilizerEnd p).comp (contMDiff_fst (J := I))).contMDiffAt.clm_apply hL
  apply ((X.contMDiff_reflection_apply.contMDiffAt).comp (k,q)
    (((heval m).comp contMDiff_fst).contMDiffAt.prodMk (he.contMDiffAt.comp _ hA))).congr_of_eventuallyEq
  have hm' : ContinuousAt (fun z : X.isomStabilizer p × X.M => X.reflection m z.2) (k,q) :=
    (X.reflection m).continuous.continuousAt.comp continuousAt_snd
  have hmem : X.reflection m q ∈ exp '' Metric.ball (0 : V X p) r := by
    rw [hm]; exact hN.self_mem_image
  filter_upwards [hm'.preimage_mem_nhds (hN.isOpen_image.mem_nhds hmem)] with z hz
  change z.1.val.val z.2 = X.reflection (z.1.val.val m) (exp (X.stabilizerEnd p z.1 (L z)))
  rw [show exp (X.stabilizerEnd p z.1 (L z)) = z.1.val.val (exp (L z)) from X.stabilizerEnd_exp ..,
    show exp (L z) = X.reflection m z.2 from riemannianExp_riemannianLog hz, ← X.map_reflection,
    X.reflection_square]

section Families
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] {a : N} {f : N → X.isomStabilizer p}

private theorem smoothUnitsAt {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {u : N → Rˣ} (h : ContMDiffAt J (model R) ∞ (fun x => (u x).val) a) :
    ContMDiffAt J (model R) ∞ u a := by
  let i := Units.isOpenEmbedding_val (R := R)
  have hi := (contMDiffOn_isOpenEmbedding_symm (I := model R) (n := ∞) i).contMDiffAt
    (i.isOpen_range.mem_nhds (mem_range_self (u a)))
  exact (hi.comp a h).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
    (i.toOpenPartialHomeomorph_left_inv Units.val (x := u x)).symm)

/-- Point evaluations test smoothness of a continuous stabilizer-valued family. Logarithms
of the images of finitely many short geodesics recover the columns of the derivative. -/
theorem contMDiffAt_stabilizer_of_apply (hc : ContinuousAt f a)
    (hf : ∀ q : X.M, ContMDiffAt J (model X.E) ∞ (fun x => (f x).val.val q) a) :
    ContMDiffAt J (model (X.stabilizerLieModel p)) ∞ f a := by
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := model (Op X p)) (X.matrixRange_closed p)
  let := d.chartedSpace
  let := d.lieGroup
  apply (X.stabilizerLocalHomeomorph p).contMDiffAt_chartedSpaceComap_iff.mpr
  refine ⟨hc, ?_⟩
  apply (ContMDiffAt.iff_comp_isImmersionAt (d.isSmoothEmbedding_subtypeVal.isImmersion.isImmersionAt _)).mpr
  refine ⟨((X.continuous_stabilizerMatrix p).subtype_mk _).continuousAt.comp hc, ?_⟩
  apply smoothUnitsAt (R := Op X p)
  let b := Module.finBasis ℝ (V X p)
  let e := ((b.constr ℝ (M' := V X p)).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  change ContMDiffAt J (model (Op X p)) ∞ (fun x => X.stabilizerEnd p (f x)) a
  let ι := Fin (Module.finrank ℝ (V X p))
  suffices hh : ContMDiffAt J (model (ι → V X p)) ∞
      (fun x => e.symm (X.stabilizerEnd p (f x))) a by
    have h₁ : ContMDiff (model (ι → V X p)) (model (Op X p)) ∞ e :=
      ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := ι → V X p) (F := Op X p) e.toContinuousLinearMap
    exact (h₁.contMDiffAt.comp a hh).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => (e.apply_symm_apply _).symm)
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  change ContMDiffAt J (model (V X p)) ∞ (fun x => X.stabilizerEnd p (f x) (b i)) a
  let I := model X.E
  obtain ⟨r,hr,hN⟩ := exists_isNormalDomain_ball (I := I) p
  let v := b i
  let c := r / (‖v‖ + 1)
  have hc' : 0 < c := div_pos hr (by positivity)
  have hb : c • v ∈ Metric.ball (0 : V X p) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc'.le]
    dsimp [c]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
  let q := riemannianExp I X.M p (c • v)
  have hm (x : N) : X.stabilizerEnd p (f x) (c • v) ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right, stabilizerEnd_norm] using hb
  have ha : (f a).val.val q ∈ riemannianExp I X.M p '' Metric.ball 0 r :=
    ⟨_,hm a,X.stabilizerEnd_exp p (f a) _⟩
  have hl := (hN.contMDiffOn_riemannianLog.contMDiffAt (hN.isOpen_image.mem_nhds ha)).comp a (hf q)
  apply ((contMDiffAt_const (I' := model ℝ) (c := c⁻¹)).smul hl).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  change X.stabilizerEnd p (f x) v = c⁻¹ • riemannianLog I X.M p _ ((f x).val.val q)
  rw [← X.stabilizerEnd_exp p (f x) (c • v), hN.riemannianLog_riemannianExp (hm x), map_smul,
    inv_smul_smul₀ hc'.ne']

end Families
end CartanDetection.SymmetricSpace
