module
public import CartanDetection.Lib.Transvection
public import TauCeti.Topology.Algebra.Group.Quotient.LocalSection
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
public import CartanDetection.Lib.SmoothReflection

/-! The projection from the identity component of the isometry group is a principal
bundle. A local section near y moves y to q by reflecting at the geodesic midpoint. -/
@[expose] public section
noncomputable section
open Manifold Bundle Set TauCeti.Manifold
open scoped ContDiff Manifold
namespace CartanDetection.SymmetricSpace
variable (X : SymmetricSpace)

def orbitMap (p : X.M) : C(X.isomComponent, X.M) :=
  ⟨fun g => g.val p, ((IsometryEquiv.continuous_iff.mp continuous_id) p).comp continuous_subtype_val⟩

def isomStabilizer (p : X.M) : Subgroup X.isomComponent where
  carrier := {g | g.val p = p}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by change g.val (h.val p) = p; rw [hh, hg]
  inv_mem' {g} hg := g.val.injective (by simpa using hg.symm)

theorem orbitMap_fiber (p : X.M) (a b : X.isomComponent) :
    X.orbitMap p a = X.orbitMap p b ↔ a⁻¹ * b ∈ X.isomStabilizer p := by
  change a.val p = b.val p ↔ a.val.symm (b.val p) = p
  rw [IsometryEquiv.symm_apply_eq]
  exact eq_comm

instance (p : X.M) : CompactSpace (X.isomStabilizer p) :=
  isCompact_iff_compactSpace.mp ((isClosed_singleton.preimage (X.orbitMap p).continuous).isCompact :
    IsCompact ((X.orbitMap p) ⁻¹' {p}))

/-- A local section and its inverse act by smooth families of isometries, before
we put a smooth structure on the total group itself. -/
structure OrbitSection (p y : X.M) where
  U : Set X.M
  isOpen : IsOpen U
  mem : y ∈ U
  s : X.M → X.isomComponent
  cont : ContinuousOn s U
  section_eq : ∀ q ∈ U, X.orbitMap p (s q) = q
  smoothAt : ∀ q ∈ U, ∀ x, ContMDiffAt ((model X.E).prod (model X.E)) (model X.E) ∞
    (fun z : X.M × X.M => (s z.1).val z.2) (q,x)
  invSmoothAt : ∀ q ∈ U, ∀ x, ContMDiffAt ((model X.E).prod (model X.E)) (model X.E) ∞
    (fun z : X.M × X.M => (s z.1)⁻¹.val z.2) (q,x)

theorem nonempty_orbitSection (p y : X.M) : Nonempty (X.OrbitSection p y) := by
  obtain ⟨g,hg⟩ := X.isomComponent_transitive p y
  let I := model X.E
  obtain ⟨r, _, hN⟩ := exists_isNormalDomain_ball (I := I) y
  let B := Metric.ball (0 : TangentSpace I y) r
  let exp := riemannianExp I X.M y
  let log := riemannianLog I X.M y B
  have hexp : ContMDiff (model (TangentSpace I y)) I ∞ exp := by
    have h := contMDiffOn_riemannianExp (I := I) y
    rwa [expDomain_eq_univ_of_compactSpace, contMDiffOn_univ] at h
  let mid (q : X.M) := exp ((1/2 : ℝ) • log q)
  have hmid : ContMDiffOn I I ∞ mid (exp '' B) :=
    hexp.comp_contMDiffOn ((contMDiffOn_const (I' := model ℝ)).smul hN.contMDiffOn_riemannianLog)
  let τ (q : X.M) : X.isomComponent := ⟨_, X.transvection_mem y (mid q)⟩
  refine ⟨⟨exp '' B, hN.isOpen_image, hN.self_mem_image, fun q => τ q * g, ?_, ?_, ?_, ?_⟩⟩
  · apply ContinuousOn.mul _ continuousOn_const
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      ((X.continuous_reflection.comp_continuousOn hmid.continuousOn).mul continuousOn_const)
  · intro q hq
    change X.reflection (mid q) ((X.reflection y)⁻¹ (g.val p)) = q
    rw [hg, show (X.reflection y)⁻¹ y = y from (X.reflection y).injective (by simp)]
    have he := X.reflection_at_time y (log q) (1/2) (-(1/2))
    dsimp only at he
    norm_num at he
    rw [show mid q = _ from riemannianExp_smul y (log q) (1/2), he, ← riemannianExp_def]
    exact riemannianExp_riemannianLog hq
  · intro q hq x
    let c := (X.reflection y)⁻¹ * g.val
    have hc : ContMDiff I I ∞ c := c.isometry.contMDiff
    exact X.contMDiff_reflection_apply.contMDiffAt.comp (q,x)
      (((hmid.contMDiffAt (hN.isOpen_image.mem_nhds hq)).comp _ contMDiffAt_fst).prodMk
        (hc.comp contMDiff_snd).contMDiffAt)
  · intro q hq x
    let c := g.val⁻¹ * X.reflection y
    have hc : ContMDiff I I ∞ c := c.isometry.contMDiff
    have hs (a : X.M) : (X.reflection a)⁻¹ = X.reflection a := by
      apply inv_eq_of_mul_eq_one_right; ext v; exact X.reflection_square a v
    apply (hc.contMDiffAt.comp (q,x) (X.contMDiff_reflection_apply.contMDiffAt.comp (q,x)
      (((hmid.contMDiffAt (hN.isOpen_image.mem_nhds hq)).comp _ contMDiffAt_fst).prodMk
        contMDiffAt_snd))).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro z
    change (X.reflection (mid z.1) * (X.reflection y)⁻¹ * g.val)⁻¹ z.2 = _
    simp only [mul_inv_rev, inv_inv, hs]; rfl

def orbitSection (p y : X.M) : X.OrbitSection p y := (X.nonempty_orbitSection p y).some

theorem orbitMap_localSection (p y : X.M) : ∃ U : Set X.M, IsOpen U ∧ y ∈ U ∧
    ∃ s : X.M → X.isomComponent, ContinuousOn s U ∧ ∀ q ∈ U, X.orbitMap p (s q) = q :=
  let t := X.orbitSection p y
  ⟨t.U,t.isOpen,t.mem,t.s,t.cont,t.section_eq⟩

theorem exists_orbitMap_trivialization (p y : X.M) :
    ∃ e : Bundle.Trivialization (X.isomStabilizer p) (X.orbitMap p), y ∈ e.baseSet := by
  obtain ⟨U,hU,hy,s,hs,he⟩ := X.orbitMap_localSection p y
  exact ⟨(X.isomStabilizer p).localSectionTrivializationOfCosetFibers (X.orbitMap p).continuous
    (X.orbitMap_fiber p) U hU s hs he, by simpa using hy⟩

theorem orbitMap_serreFibration (p : X.M) : TauCeti.TopCat.serreFibrations (TopCat.ofHom (X.orbitMap p)) :=
  TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization (X.exists_orbitMap_trivialization p)

end CartanDetection.SymmetricSpace
