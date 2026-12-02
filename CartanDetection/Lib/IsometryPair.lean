module
public import CartanDetection.Lib.IsometryAtlas
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import CartanDetection.Lib.SmoothReflection

/-! The identity-component symmetric pair of a compact simply connected symmetric space.
The orbit projection has connected stabilizer, which is precisely the identity component
of the centralizer of the base-point reflection. This does not yet lift the pair to a
simply connected compact Lie group. -/
@[expose] public section
noncomputable section
open Manifold Bundle Set TauCeti.Manifold CategoryTheory
open scoped Manifold ContDiff Topology
namespace CartanDetection.SymmetricSpace
variable (X : SymmetricSpace) (p : X.M)

/-- Product atlas for the transitive compact Lie group of isometries. -/
abbrev isometryCharts := IsometryAtlas.charts X p

instance isomComponent_pathConnected : PathConnectedSpace X.isomComponent := by
  let p := X.inhabited.some
  let := X.isometryCharts p
  let : LocallyPathConnectedSpace (ModelProd X.E (X.stabilizerLieModel p)) :=
    inferInstanceAs (LocallyPathConnectedSpace (X.E × X.stabilizerLieModel p))
  let := ChartedSpace.locallyPathConnectedSpace (ModelProd X.E (X.stabilizerLieModel p)) X.isomComponent
  exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance

/-- A nonempty fibre of a Serre fibration over X is path connected when the total
space is path connected. Use π₁(X) = 0 in the boundary sequence at π₀. -/
theorem fiber_pathConnected {E : Type} [TopologicalSpace E] [PathConnectedSpace E]
    (proj : C(E,X.M)) (hproj : TauCeti.TopCat.serreFibrations (TopCat.ofHom proj))
    (e₀ : (TopCat.ofHom proj).fiber p) : PathConnectedSpace ((TopCat.ofHom proj).fiber p) := by
  let f := TopCat.ofHom proj
  have hj (y : f.fiber p) : Joined e₀ y := by
    obtain ⟨c, hc⟩ := (TauCeti.TopCat.joined_iff_mem_range_fibrationBoundary
      hproj (e := e₀) y).mp (PathConnectedSpace.joined _ _)
    have : Subsingleton (HomotopyGroup (Option (Fin 0)) X.M p) :=
      (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).injective.subsingleton
    rw [Subsingleton.elim c ⟦GenLoop.const⟧, TauCeti.TopCat.fibrationBoundary_const] at hc
    simpa only [GenLoop.const_apply, genLoopHomeoOfIsEmpty_symm_apply] using
      HomotopyGroup.mk_eq_mk_iff_joined.mp hc
  exact ⟨⟨e₀⟩, fun a b => (hj a).symm.trans (hj b)⟩

instance stabilizer_pathConnected : PathConnectedSpace (X.isomStabilizer p) :=
  X.fiber_pathConnected p (X.orbitMap p) (X.orbitMap_serreFibration p) ⟨1,rfl⟩

/-- Centralizer of the point reflection, taken inside the identity component of Isom(X).
The reflection itself need not belong to that component. -/
def reflectionCentralizer : Subgroup X.isomComponent :=
  (Subgroup.centralizer {X.reflection p}).comap X.isomComponent.subtype

theorem stabilizer_le_centralizer : X.isomStabilizer p ≤ X.reflectionCentralizer p := by
  intro g hg
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  ext x
  change g.val (X.reflection p x) = X.reflection p (g.val x)
  rw [X.map_reflection, show g.val p = p from hg]

/-- p is isolated among fixed points of its reflection. -/
theorem exists_open_reflection_fixed (p : X.M) : ∃ U : Set X.M, IsOpen U ∧ p ∈ U ∧
    ∀ x ∈ U, X.reflection p x = x → x = p := by
  let I := model X.E
  obtain ⟨r, _, hN⟩ := exists_isNormalDomain_ball (I := I) p
  refine ⟨_,hN.isOpen_image,hN.self_mem_image,?_⟩
  rintro _ ⟨v,hv,rfl⟩ hf
  rw [X.reflection_exp] at hf
  have hn : -v ∈ Metric.ball 0 r := by simpa [Metric.mem_ball] using hv
  have he := hN.injOn hn hv hf
  have hz : (2 : ℝ) • v = 0 := (two_smul ℝ v).trans ((congrArg (· + v) he.symm).trans (neg_add_cancel v))
  have hv0 : v = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  simp [hv0]

theorem centralizerComponent_le_stabilizer :
    (Subgroup.connectedComponentOfOne (X.reflectionCentralizer p)).map
      (X.reflectionCentralizer p).subtype ≤ X.isomStabilizer p := by
  let C := Subgroup.connectedComponentOfOne (X.reflectionCentralizer p)
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let f (c : C) := X.orbitMap p c.val.val
  have hc : Continuous f := (X.orbitMap p).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hf (c : C) : X.reflection p (f c) = f c := by
    have h := (Subgroup.mem_centralizer_singleton_iff.mp c.val.prop).eq
    have he := DFunLike.congr_fun h p
    change c.val.val.val (X.reflection p p) = X.reflection p (f c) at he
    rw [X.reflection_fix] at he
    exact he.symm
  obtain ⟨U,hU,hp,hu⟩ := X.exists_open_reflection_fixed p
  have he : f ⁻¹' U = f ⁻¹' {p} := by
    ext c
    change f c ∈ U ↔ f c = p
    exact ⟨fun h => hu _ h (hf c), fun h => h.symm ▸ hp⟩
  have hcl : IsClopen (f ⁻¹' {p}) := ⟨isClosed_singleton.preimage hc, he ▸ hU.preimage hc⟩
  have hall := hcl.eq_univ (show (f ⁻¹' {p}).Nonempty from ⟨1,rfl⟩)
  rintro g ⟨k,hk,rfl⟩
  exact (show (⟨k,hk⟩ : C) ∈ f ⁻¹' {p} by rw [hall]; trivial)

theorem stabilizer_eq_centralizerComponent :
    X.isomStabilizer p = (Subgroup.connectedComponentOfOne (X.reflectionCentralizer p)).map
      (X.reflectionCentralizer p).subtype := by
  apply le_antisymm _ (X.centralizerComponent_le_stabilizer p)
  intro g hg
  let i := Subgroup.inclusion (X.stabilizer_le_centralizer p)
  have hc : Continuous i := continuous_subtype_val.subtype_mk _
  have he : i 1 = 1 := map_one _
  have hm := (isConnected_range hc).isPreconnected.subset_connectedComponent
    (show 1 ∈ range i from ⟨1, he⟩) (mem_range_self (⟨g,hg⟩ : X.isomStabilizer p))
  exact ⟨_, hm, rfl⟩

/-- The symmetric involution of the transitive isometry component: conjugate by s_p
in the full isometry group. -/
def isometryInvolution : X.isomComponent ≃ₜ* X.isomComponent := by
  let s := X.reflection p
  have hs : s * s = 1 := by ext x; exact X.reflection_square p x
  let F (g : X.isomComponent) := s * g.val * s
  have hF : Continuous F := (continuous_const.mul continuous_subtype_val).mul continuous_const
  have h1 : F 1 = 1 := by simpa [F] using hs
  have hm (g : X.isomComponent) : F g ∈ X.isomComponent :=
    (isConnected_range hF).isPreconnected.subset_connectedComponent
      (show 1 ∈ range F from ⟨1,h1⟩) (mem_range_self g)
  let f (g : X.isomComponent) : X.isomComponent := ⟨F g,hm g⟩
  have hff : Function.Involutive f := fun g => Subtype.ext (by
    change s * (s * g.val * s) * s = g.val
    simp only [mul_assoc, hs, mul_one]; rw [← mul_assoc, hs, one_mul])
  exact { toFun := f, invFun := f, left_inv := hff, right_inv := hff
          map_mul' := fun a b => Subtype.ext (by
            change s * (a.val * b.val) * s = s * a.val * s * (s * b.val * s)
            simp only [mul_assoc]; rw [← mul_assoc s s, hs, one_mul])
          continuous_toFun := hF.subtype_mk hm
          continuous_invFun := hF.subtype_mk hm }

theorem isometryInvolution_square : Function.Involutive (X.isometryInvolution p) :=
  (X.isometryInvolution p).left_inv

theorem isometryInvolution_fixed (g : X.isomComponent) :
    X.isometryInvolution p g = g ↔ g ∈ X.reflectionCentralizer p := by
  let s := X.reflection p
  have hs : s * s = 1 := by ext x; exact X.reflection_square p x
  change _ ↔ g.val ∈ Subgroup.centralizer {s}
  rw [Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy]
  change (⟨s * g.val * s, _⟩ : X.isomComponent) = g ↔ g.val * s = s * g.val
  rw [Subtype.ext_iff]
  constructor
  · intro h
    change s * g.val * s = g.val at h
    simpa only [mul_assoc, hs, mul_one] using (congrArg (· * s) h).symm
  · intro h
    change s * g.val * s = g.val
    rw [← h, mul_assoc, hs, mul_one]

attribute [local instance] IsometryAtlas.charts

theorem isometryInvolution_smooth : ContMDiff (IsometryAtlas.I X p) (IsometryAtlas.I X p) ∞
    (X.isometryInvolution p) := fun g => IsometryAtlas.smoothAt_of_eval X p
      (X.isometryInvolution p).continuous.continuousAt fun q =>
        (X.symmetry p).choose_spec.1.contMDiffAt.comp g ((IsometryAtlas.smooth_apply X p).contMDiffAt.comp g
          (contMDiffAt_id.prodMk (contMDiffAt_const (c := X.reflection p q))))

theorem orbitMap_smooth : ContMDiff (IsometryAtlas.I X p) (model X.E) ∞ (X.orbitMap p) :=
  (IsometryAtlas.smooth_apply X p).comp (contMDiff_id.prodMk (contMDiff_const (c := p)))

set_option maxHeartbeats 1200000 in
/-- The orbit differential is onto at every isometry. Translate the smooth local section
on the right so that it passes through the prescribed point of the fibre. -/
theorem surjective_orbitMap_deriv (g : X.isomComponent) :
    Function.Surjective (mfderiv (IsometryAtlas.I X p) (model X.E) (X.orbitMap p) g) := by
  let y := X.orbitMap p g
  let t := X.orbitSection p y
  let k := (t.s y)⁻¹ * g
  have hk : k ∈ X.isomStabilizer p := (X.orbitMap_fiber p _ _).mp (t.section_eq y t.mem)
  let s (z : X.M) := t.s z * k
  have hs : ContMDiffAt (model X.E) (IsometryAtlas.I X p) ∞ s y :=
    IsometryAtlas.smoothAt_of_eval X p ((t.cont.continuousAt (t.isOpen.mem_nhds t.mem)).mul
      continuousAt_const) fun q => (t.smoothAt y t.mem (k.val q)).comp y
        (contMDiffAt_id.prodMk contMDiffAt_const)
  have hsg : s y = g := mul_inv_cancel_left _ _
  have eq : X.orbitMap p ∘ s =ᶠ[𝓝 y] id := by
    filter_upwards [t.isOpen.mem_nhds t.mem] with z hz
    change (t.s z).val (k.val p) = z
    rw [show k.val p = p from hk]; exact t.section_eq z hz
  intro v
  refine ⟨mfderiv (model X.E) (IsometryAtlas.I X p) s y v, ?_⟩
  have h := mfderiv_comp_apply_of_eq y ((X.orbitMap_smooth p).mdifferentiable (by simp) g)
    (hs.mdifferentiableAt (by simp)) hsg v
  exact h.symm.trans (congrArg (fun A : X.E →L[ℝ] X.E => A v)
    ((eq.mfderiv_eq (I := model X.E) (I' := model X.E)).trans (mfderiv_id ..)))

local instance plainCharts : ChartedSpace (X.E × X.stabilizerLieModel p) X.isomComponent :=
  IsometryAtlas.charts X p

/-- The compact acting group before taking a simply connected cover. -/
def actingGroup : CompactLie where
  E := X.E × X.stabilizerLieModel p
  modelNorm := inferInstance
  modelSpace := inferInstance
  modelFinite := inferInstance
  G := X.isomComponent
  charts := IsometryAtlas.charts X p
  smooth := Eq.mpr (congrArg (fun I => IsManifold I ∞ X.isomComponent)
    (show model (X.E × X.stabilizerLieModel p) = IsometryAtlas.I X p from modelWithCornersSelf_prod))
    (IsometryAtlas.manifold X p)
  lie := Eq.mpr (congrArg (fun I => LieGroup I ∞ X.isomComponent)
    (show model (X.E × X.stabilizerLieModel p) = IsometryAtlas.I X p from modelWithCornersSelf_prod))
    (IsometryAtlas.lieGroup X p)

end CartanDetection.SymmetricSpace
