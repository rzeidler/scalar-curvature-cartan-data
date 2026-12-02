module
public import CartanDetection.Lib.StabilizerLie
public import TauCeti.Geometry.Manifold.Gluing.Basic

/-! The isometry component as a Lie group. Glue the products of an orbit neighbourhood
with the stabilizer. Smoothness of transitions can be tested by point evaluations, since
those evaluations test smoothness in the closed matrix stabilizer. -/
@[expose] public section
noncomputable section
open Manifold Bundle Set Topology Filter
open scoped ContDiff Manifold Topology
namespace CartanDetection.SymmetricSpace
namespace IsometryAtlas
variable (X : SymmetricSpace) (p : X.M)
attribute [local instance] stabilizerCharts stabilizerLieGroup

abbrev I := (model X.E).prod (model (X.stabilizerLieModel p))

def triv (y : X.M) :=
  let t := X.orbitSection p y
  (X.isomStabilizer p).localSectionTrivializationOfCosetFibers (X.orbitMap p).continuous
    (X.orbitMap_fiber p) t.U t.isOpen t.s t.cont t.section_eq

/-- Orbit charts have parameters (q,k) with q in the local-section domain. -/
def piece (y : X.M) : TopologicalSpace.Opens (X.M × X.isomStabilizer p) :=
  ⟨(triv X p y).target,(triv X p y).open_target⟩

private theorem baseSet_eq (y : X.M) : (triv X p y).baseSet = (X.orbitSection p y).U :=
  Subgroup.localSectionTrivializationOfCosetFibers_baseSet ..

private theorem mem_U {y : X.M} (u : piece X p y) : u.val.1 ∈ (X.orbitSection p y).U :=
  baseSet_eq X p y ▸ (triv X p y).mem_target.mp u.prop

def param (y : X.M) (u : piece X p y) : X.isomComponent :=
  (triv X p y).toOpenPartialHomeomorph.symm u.val

theorem param_eq (y : X.M) (u : piece X p y) :
    param X p y u = (X.orbitSection p y).s u.val.1 * u.val.2.val :=
  Subgroup.localSectionTrivializationOfCosetFibers_symm_apply ..

theorem param_open (y : X.M) : IsOpenEmbedding (param X p y) :=
  (triv X p y).toOpenPartialHomeomorph.symm.isOpenEmbedding_restrict

theorem cover (g : X.isomComponent) : ∃ y, g ∈ range (param X p y) := by
  let y := X.orbitMap p g
  let e := triv X p y
  have hg : g ∈ e.source := e.mem_source.mpr (baseSet_eq X p y ▸ (X.orbitSection p y).mem)
  exact ⟨y,⟨e g,e.map_source hg⟩,e.left_inv hg⟩

private theorem param_base (y : X.M) (u : piece X p y) : X.orbitMap p (param X p y u) = u.val.1 := by
  rw [param_eq]
  change ((X.orbitSection p y).s u.val.1).val (u.val.2.val.val p) = _
  rw [show u.val.2.val.val p = p from u.val.2.prop]
  exact (X.orbitSection p y).section_eq _ (mem_U X p u)

private theorem smooth_param_apply (y : X.M) : ContMDiff ((I X p).prod (model X.E)) (model X.E) ∞
    (fun z : piece X p y × X.M => (param X p y z.1).val z.2) := by
  intro ⟨u,q⟩
  have h₁ := (contMDiff_subtype_val (I := I X p) (U := piece X p y) (n := ∞)).comp
    (contMDiff_fst (N := X.M) (J := model X.E))
  simp only [param_eq]
  exact ((X.orbitSection p y).smoothAt u.val.1 (mem_U X p u) (u.val.2.val.val q)).comp (u,q)
    ((contMDiff_fst.comp h₁).contMDiffAt.prodMk ((X.contMDiff_stabilizer_apply p).contMDiffAt.comp _
      ((contMDiff_snd.comp h₁).contMDiffAt.prodMk contMDiffAt_snd)))

private theorem smooth_param_inv_apply (y : X.M) : ContMDiff ((I X p).prod (model X.E)) (model X.E) ∞
    (fun z : piece X p y × X.M => (param X p y z.1)⁻¹.val z.2) := by
  intro ⟨u,q⟩
  have h₁ := (contMDiff_subtype_val (I := I X p) (U := piece X p y) (n := ∞)).comp
    (contMDiff_fst (N := X.M) (J := model X.E))
  simp only [param_eq, mul_inv_rev]
  have hs := ((X.orbitSection p y).invSmoothAt u.val.1 (mem_U X p u) q).comp (u,q)
    ((contMDiff_fst.comp h₁).contMDiffAt.prodMk contMDiffAt_snd)
  have hi := (X.contMDiff_stabilizer_apply p).contMDiffAt.comp (u,q)
    ((contMDiff_snd.comp h₁).inv.contMDiffAt.prodMk hs)
  exact hi

section Test
variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

private theorem param_test (y : X.M) {f : N → piece X p y} {x : N} (hc : ContinuousAt f x)
    (he : ∀ q, ContMDiffAt J (model X.E) ∞ (fun a => (param X p y (f a)).val q) x) :
    ContMDiffAt J (I X p) ∞ f x := by
  apply (ContMDiffAt.subtypeVal_comp_iff (piece X p y) f x).mp
  have hb : ContMDiffAt J (model X.E) ∞ (fun a => (f a).val.1) x :=
    (he p).congr_of_eventuallyEq (Eventually.of_forall fun a => (param_base X p y (f a)).symm)
  refine hb.prodMk (X.contMDiffAt_stabilizer_of_apply p (continuous_snd.continuousAt.comp
    (continuous_subtype_val.continuousAt.comp hc)) fun q => ?_)
  let t := X.orbitSection p y
  apply ((t.invSmoothAt _ (mem_U X p (f x)) _).comp x (hb.prodMk (he q))).congr_of_eventuallyEq
  apply Eventually.of_forall; intro a
  simp only [Function.comp_apply, param_eq]
  change (f a).val.2.val.val q = ((t.s (f a).val.1).val)⁻¹
    ((t.s (f a).val.1).val ((f a).val.2.val.val q))
  simp

end Test

private theorem transition (y z : X.M) (a : piece X p y) (b : piece X p z)
    (hab : param X p y a = param X p z b) : ∃ T : piece X p y → piece X p z,
    ContMDiffAt (I X p) (I X p) ∞ T a ∧ param X p z ∘ T =ᶠ[𝓝 a] param X p y := by
  let : Nonempty (piece X p z) := ⟨b⟩
  let e := (param_open X p z).toOpenPartialHomeomorph _
  let T := e.symm ∘ param X p y
  have ha : param X p y a ∈ range (param X p z) := ⟨b,hab.symm⟩
  have ht := (param_open X p z).isOpen_range.mem_nhds ha
  have hc := (param_open X p y).continuous.continuousAt (x := a)
  have he : param X p z ∘ T =ᶠ[𝓝 a] param X p y := by
    filter_upwards [hc.preimage_mem_nhds ht] with c hc
    exact (param_open X p z).toOpenPartialHomeomorph_right_inv _ hc
  have ht' : e.target ∈ 𝓝 (param X p y a) := by
    simpa only [e, IsOpenEmbedding.toOpenPartialHomeomorph_target] using ht
  refine ⟨T,param_test X p z ((e.continuousOn_symm.continuousAt ht').comp hc) (fun q => ?_),he⟩
  apply (((smooth_param_apply X p y).comp (contMDiff_id.prodMk (contMDiff_const (c := q)))).contMDiffAt).congr_of_eventuallyEq
  exact he.fun_comp (fun g : X.isomComponent => g.val q)

@[instance_reducible] def charts := TauCeti.chartedSpaceOfIsOpenEmbedding
  (H := ModelProd X.E (X.stabilizerLieModel p)) (param_open X p) (cover X p)
attribute [local instance] charts

private theorem piece_manifold (y : X.M) : IsManifold (I X p) ∞ (piece X p y) := inferInstance

instance manifold : IsManifold (I X p) ∞ X.isomComponent := by
  let := piece_manifold X p
  exact TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (I := I X p) (φ := param X p)
    (param_open X p) (cover X p) (transition X p)

theorem param_localDiff (y : X.M) : IsLocalDiffeomorph (I X p) (I X p) ∞ (param X p y) := by
  exact @TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding ℝ _ _ _ _ _ _ (I X p) ∞ X.M
    (fun t => piece X p t) (fun _ => inferInstance) (fun _ => inferInstance) _ _ (param X p)
    (param_open X p) (cover X p) (transition X p) (piece_manifold X p) y

section TestGroup
variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

set_option maxHeartbeats 1200000 in
/-- A continuous isometry-valued family is smooth if each evaluation is smooth. -/
theorem smoothAt_of_eval {f : N → X.isomComponent} {x : N} (hc : ContinuousAt f x)
    (he : ∀ q, ContMDiffAt J (model X.E) ∞ (fun a => (f a).val q) x) :
    ContMDiffAt J (I X p) ∞ f x := by
  obtain ⟨y,u,hu⟩ := cover X p (f x)
  let h := param_localDiff X p y u
  let T := h.localInverse ∘ f
  have hi : ContMDiffAt (I X p) (I X p) ∞ h.localInverse (f x) := hu ▸ h.contMDiffAt_localInverse
  have ht : ContinuousAt T x := hi.continuousAt.comp hc
  have eq : param X p y ∘ T =ᶠ[𝓝 x] f :=
    hc.eventually (show param X p y ∘ h.localInverse =ᶠ[𝓝 (f x)] id from
      hu ▸ h.localInverse_eventuallyEq_right)
  have hT := param_test X p y ht (fun q => (he q).congr_of_eventuallyEq
    (eq.fun_comp (fun g : X.isomComponent => g.val q)))
  exact ((param_localDiff X p y (T x)).contMDiffAt.comp x hT).congr_of_eventuallyEq eq.symm

end TestGroup

private theorem smooth_apply_of_param {A : X.isomComponent → X.M → X.M}
    (hA : ∀ y, ContMDiff ((I X p).prod (model X.E)) (model X.E) ∞
      (fun z : piece X p y × X.M => A (param X p y z.1) z.2)) :
    ContMDiff ((I X p).prod (model X.E)) (model X.E) ∞
      (fun z : X.isomComponent × X.M => A z.1 z.2) := by
  rintro ⟨g,q⟩
  obtain ⟨y,u,rfl⟩ := cover X p g
  let h := param_localDiff X p y u
  apply ((hA y).contMDiffAt.comp (param X p y u,q)
    ((h.contMDiffAt_localInverse.comp (param X p y u,q) contMDiffAt_fst).prodMk contMDiffAt_snd)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually h.localInverse_eventuallyEq_right] with z hz
  exact congrArg (fun g => A g z.2) hz.symm

theorem smooth_apply : ContMDiff ((I X p).prod (model X.E)) (model X.E) ∞
    (fun z : X.isomComponent × X.M => z.1.val z.2) :=
  smooth_apply_of_param X p (A := fun g q => g.val q) (smooth_param_apply X p)

theorem smooth_inv_apply : ContMDiff ((I X p).prod (model X.E)) (model X.E) ∞
    (fun z : X.isomComponent × X.M => z.1⁻¹.val z.2) :=
  smooth_apply_of_param X p (A := fun g q => g⁻¹.val q) (smooth_param_inv_apply X p)

/-- Lie group operations for the glued isometry atlas. -/
theorem lieGroup : LieGroup (I X p) ∞ X.isomComponent where
  contMDiff_mul := fun a => smoothAt_of_eval X p continuous_mul.continuousAt fun q =>
    (smooth_apply X p).contMDiffAt.comp a (contMDiffAt_fst.prodMk
      ((smooth_apply X p).contMDiffAt.comp a (contMDiffAt_snd.prodMk (contMDiffAt_const (c := q)))))
  contMDiff_inv := fun a => smoothAt_of_eval X p continuous_inv.continuousAt fun q =>
    (smooth_inv_apply X p).contMDiffAt.comp a (contMDiffAt_id.prodMk (contMDiffAt_const (c := q)))

end IsometryAtlas
end CartanDetection.SymmetricSpace
