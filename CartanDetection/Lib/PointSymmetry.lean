module
public import CartanDetection.GeometryBase
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Topology.MetricSpace.Isometry.Group

/-! Point reflections and transvections, before choosing a Lie group presentation. -/
@[expose] public section
noncomputable section
open Manifold TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace CartanDetection.SymmetricSpace
variable (X : SymmetricSpace)

def reflection (p : X.M) : X.M ≃ᵢ X.M := (X.symmetry p).choose

@[simp] theorem reflection_fix (p : X.M) : X.reflection p p = p := (X.symmetry p).choose_spec.2.1

theorem reflection_square (p : X.M) : Function.Involutive (X.reflection p) :=
  (X.symmetry p).choose_spec.2.2.1

theorem reflection_deriv (p : X.M) (v : X.E) :
    mfderiv (model X.E) (model X.E) (X.reflection p) p v = -v :=
  (X.symmetry p).choose_spec.2.2.2 v

theorem reflection_geodesic (p : X.M) (v : TangentSpace (model X.E) p) (s : ℝ) :
    X.reflection p (maximalGeodesic (model X.E) X.M p v s) =
      maximalGeodesic (model X.E) X.M p v (-s) := by
  let I := model X.E
  let σ := (X.reflection p).toRiemannianIsometry I I
  have he := σ.maximalGeodesic_mfderiv p v s
  have hf : (σ : X.M → X.M) = X.reflection p := IsometryEquiv.coe_toRiemannianIsometry _
  have h₁ := congrArg (fun f : X.M → X.M => maximalGeodesic I X.M (f p)
    (mfderiv I I f p v) s) hf
  have h₂ := congrFun hf (maximalGeodesic I X.M p v s)
  have h := h₁.symm.trans (he.trans h₂)
  have hbase (q : X.M) (e : q = p) (w : X.E) :
      maximalGeodesic I X.M q w s = maximalGeodesic I X.M p w s := e ▸ rfl
  change maximalGeodesic I X.M (X.reflection p p) (mfderiv I I (X.reflection p) p v) s = _ at h
  refine h.symm.trans ((hbase _ (X.reflection_fix p) _).trans ?_)
  refine (congrArg (fun w : X.E => maximalGeodesic I X.M p w s) (X.reflection_deriv p v)).trans ?_
  change maximalGeodesic (model X.E) X.M p (-v) s = _
  rw [← neg_one_smul ℝ v, maximalGeodesic_smul, neg_one_mul]
  rw [(isGeodesicallyCompleteAt_of_compactSpace _).geodesicInterval_eq_univ]
  exact Set.mem_univ _

theorem reflection_exp (p : X.M) (v : TangentSpace (model X.E) p) :
    X.reflection p (riemannianExp (model X.E) X.M p v) =
      riemannianExp (model X.E) X.M p (-v) := by
  rw [riemannianExp_def, riemannianExp_def, reflection_geodesic,
    ← neg_one_smul ℝ v, maximalGeodesic_smul, neg_one_mul]
  rw [(isGeodesicallyCompleteAt_of_compactSpace _).geodesicInterval_eq_univ]
  exact Set.mem_univ _

/-- Reflection about γ(a) interchanges γ(a − s) and γ(a + s), at every time on a complete geodesic. -/
theorem reflection_at_time (p : X.M) (v : TangentSpace (model X.E) p) (a s : ℝ) :
    let γ := maximalGeodesic (model X.E) X.M p v
    X.reflection (γ a) (γ (a+s)) = γ (a-s) := by
  let I := model X.E
  have ht (t : ℝ) : t ∈ geodesicInterval I X.M p v :=
    (isGeodesicallyCompleteAt_of_compactSpace _).geodesicInterval_eq_univ v ▸ Set.mem_univ t
  dsimp only
  rw [sub_eq_add_neg, maximalGeodesic_add (ht a) (ht (a+s)),
    maximalGeodesic_add (ht a) (ht (a + -s))]
  exact X.reflection_geodesic ..

/-- Transitivity follows by reflecting at the midpoint of a geodesic joining p and q. -/
theorem exists_reflection_apply_eq (p q : X.M) : ∃ m : X.M, X.reflection m p = q := by
  obtain ⟨v,hv⟩ := surjective_riemannianExp_of_compactSpace (I := model X.E) p q
  refine ⟨maximalGeodesic (model X.E) X.M p v (1/2), ?_⟩
  have he := X.reflection_at_time p v (1/2) (-(1/2))
  dsimp only at he
  norm_num at he
  rw [riemannianExp_def] at hv
  exact he.trans hv

end CartanDetection.SymmetricSpace
