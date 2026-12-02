module
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Exponential.Classification
public import CartanDetection.GeometryBase
public import TauCeti.Geometry.Lie.Functor

/-! The maximal flat used in fixed-group connectedness. Maximize an abelian linear subspace of
the negative eigenspace. Its exponential generates an inverted torus: taking
the closure cannot enlarge its Lie algebra by maximality. A logarithm of a
topological generator is regular in the negative eigenspace. -/
@[expose] public section
noncomputable section
open Set Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection.Helgason
variable (U : CompactLie) (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold
abbrev LieU := LeftInvariantDerivation (model U.E) U.G
local instance : FiniteDimensional ℝ (LieU U) := finiteDimensional_leftInvariantDerivation
  (ContMDiffMul.isInteriorPoint (I := model U.E) (n := ∞) (by simp) (1 : U.G))

def IsRadial (a : Submodule ℝ (LieU U)) : Prop :=
  (∀ x ∈ a, lieMap s x = -x) ∧ ∀ x ∈ a, ∀ y ∈ a, ⁅x,y⁆ = 0

theorem exists_radial : ∃ a, Maximal (IsRadial U s) a := by
  have bot : IsRadial U s ⊥ := by simp [IsRadial]
  exact exists_maximalFor_of_wellFoundedGT _ id ⟨_,bot⟩

def radialSpace := (exists_radial U s).choose

theorem radialSpace_maximal : Maximal (IsRadial U s) (radialSpace U s) := (exists_radial U s).choose_spec

/-- Any negative vector commuting with the whole flat belongs to it. -/
theorem mem_radial_of_commute {x : LieU U} (neg : lieMap s x = -x)
    (comm : ∀ y ∈ radialSpace U s, ⁅x,y⁆ = 0) : x ∈ radialSpace U s := by
  let a := radialSpace U s
  have ha := radialSpace_maximal U s
  have parts (z : LieU U) (hz : z ∈ a ⊔ ℝ ∙ x) : ∃ u ∈ a, ∃ c : ℝ, z = u+c • x := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨_,hu,c,rfl⟩
  apply ha.2 (y := a ⊔ ℝ ∙ x) _ le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  constructor
  · intro z hz; obtain ⟨u,hu,c,rfl⟩ := parts _ hz
    simp [ha.prop.1 _ hu,neg,add_comm]
  · intro z hz w hw; obtain ⟨u,hu,c,rfl⟩ := parts _ hz; obtain ⟨v,hv,d,rfl⟩ := parts _ hw
    have hux := lie_skew u x
    simp only [comm _ hu,neg_zero] at hux
    simp [add_lie,lie_add,smul_lie,lie_smul,ha.prop.2 u hu v hv,hux.symm,comm v hv]

/-- On the abelian flat the Lie exponential is a homomorphism. -/
def flatExp : Multiplicative (radialSpace U s) →* U.G where
  toFun x := lieExp (I := model U.E) x.toAdd.val
  map_one' := lieExp_zero
  map_mul' x y := lieExp_add_of_lie_eq_zero ((radialSpace_maximal U s).prop.2 _ x.toAdd.prop _ y.toAdd.prop)

def radialTorus : Subgroup U.G := (flatExp U s).range.topologicalClosure

theorem radialTorus_isTorus : IsTorus (radialTorus U s) := by
  have h : Continuous (flatExp U s) := (contMDiff_lieExp (I := model U.E) (G := U.G)).continuous.comp
    (continuous_subtype_val.comp continuous_toAdd)
  have : ConnectedSpace (Multiplicative (radialSpace U s)) := inferInstanceAs (ConnectedSpace (radialSpace U s))
  have : IsMulCommutative (flatExp U s).range := by rw [MonoidHom.range_eq_map]; infer_instance
  exact ⟨(flatExp U s).range.isClosed_topologicalClosure.isCompact,
    (isConnected_range h).closure,Subgroup.isMulCommutative_topologicalClosure _⟩

theorem radialTorus_inverted {x : U.G} (hx : x ∈ radialTorus U s) : s x = x⁻¹ := by
  apply closure_minimal _ (isClosed_eq s.contMDiff_toFun.continuous continuous_inv) hx
  rintro _ ⟨v,rfl⟩
  change s (lieExp v.toAdd.val) = (lieExp v.toAdd.val)⁻¹
  rw [map_lieExp,(radialSpace_maximal U s).prop.1 _ v.toAdd.prop,lieExp_neg]

theorem lie_radialTorus : (lieSubalgebraOfSubgroup (I := model U.E) (radialTorus U s)).toSubmodule = radialSpace U s := by
  have hA := radialTorus_isTorus U s
  have : IsMulCommutative (radialTorus U s) := hA.isMulCommutative
  symm; apply (radialSpace_maximal U s).eq_of_le
  · refine ⟨?_,fun _ hx _ hy => lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hx hy⟩
    intro x hx
    apply oneParameterSubgroup_injective (I := model U.E)
    ext t; obtain ⟨r,rfl⟩ := Multiplicative.ofAdd.surjective t
    have hinv := radialTorus_inverted U s ((mem_lieSubalgebraOfSubgroup hA.isClosed).mp hx r)
    rw [oneParameterSubgroup_apply,oneParameterSubgroup_apply,← map_smul,← map_lieExp,smul_neg,lieExp_neg]
    exact hinv
  · intro x hx; apply (mem_lieSubalgebraOfSubgroup hA.isClosed).mpr
    intro r; exact Subgroup.le_topologicalClosure _ ⟨Multiplicative.ofAdd ⟨_,(radialSpace U s).smul_mem r hx⟩,rfl⟩

/-- The logarithm of a dense generator tests centralization of the entire flat,
including centralization by vectors in the plus eigenspace. -/
theorem exists_regular_flat : ∃ H ∈ radialSpace U s, ∀ x : LieU U,
    (⁅x,H⁆ = 0 ↔ ∀ y ∈ radialSpace U s, ⁅x,y⁆ = 0) := by
  let A := radialTorus U s
  have hA := radialTorus_isTorus U s
  obtain ⟨g,hg,hgen⟩ := hA.exists_closedZpowers_eq (I := model U.E)
  change g ∈ (radialTorus U s : Set U.G) at hg
  rw [← hA.image_lieExp_lieSubalgebraOfSubgroup (I := model U.E)] at hg
  obtain ⟨H,hH,rfl⟩ := hg
  have hr : H ∈ radialSpace U s := lie_radialTorus U s ▸ hH
  refine ⟨H,hr,fun x => ⟨fun hc => ?_,fun h => h H hr⟩⟩
  have hC : x ∈ lieSubalgebraOfSubgroup (I := model U.E) (Subgroup.centralizer (A : Set U.G)) := by
    apply (mem_lieSubalgebraOfSubgroup (Set.isClosed_centralizer _)).mpr
    intro r
    let z := lieExp (r • x)
    have hle : A ≤ Subgroup.centralizer ({z} : Set U.G) := by
      rw [show A = closedZpowers (lieExp H) from hgen.symm,closedZpowers_le (Set.isClosed_centralizer _)]
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      exact (commute_lieExp_of_lie_eq_zero (show ⁅r • x,H⁆ = 0 by rw [smul_lie,hc,smul_zero])).symm
    exact fun a ha => (Subgroup.mem_centralizer_singleton_iff.mp (hle ha)).eq
  intro y hy
  exact lie_eq_zero_of_mem_lieSubalgebraOfSubgroup_centralizer hC (show y ∈ (lieSubalgebraOfSubgroup (I := model U.E) A).toSubmodule from lie_radialTorus U s ▸ hy)

/-- Its centralizer in the minus eigenspace is precisely the radial space. -/
theorem exists_regular_radial : ∃ H ∈ radialSpace U s, ∀ x : LieU U, lieMap s x = -x →
    (⁅x,H⁆ = 0 ↔ x ∈ radialSpace U s) := by
  obtain ⟨H,hr,h⟩ := exists_regular_flat U s
  exact ⟨H,hr,fun x hx => ⟨fun hc => mem_radial_of_commute U s hx ((h x).mp hc),
    fun hm => (radialSpace_maximal U s).prop.2 _ hm _ hr⟩⟩

end CartanDetection.Helgason
