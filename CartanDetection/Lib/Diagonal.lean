module
public import CartanDetection.Lib.ChernCharacter
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Orientation.Cover.FundamentalGroup
public import TauCeti.AlgebraicTopology.Cohomology.Excision

/-! The diagonal kernel for integration along a map to X. A uniform normal radius gives
a tubular chart for the diagonal. Excision transports the tangent Thom class to the
relative cohomology of (X × X, (X × X) ∖ Δ), before forgetting supports. -/
@[expose] public section
noncomputable section
open Manifold Set Bundle CategoryTheory TauCeti TauCeti.Manifold
open scoped ContDiff Manifold
namespace CartanDetection
namespace Diagonal
variable (X : SymmetricSpace)

abbrev I := model X.E
abbrev TX := TangentBundle (I X) X.M

/-- Choose a genuine normal chart. Recording the forward map and the zero section
is essential: merely avoiding the zero section off the diagonal does not characterize a
diagonal Thom class. -/
def normalChart :
    {e : OpenPartialHomeomorph (TX X) (X.M × X.M) //
      (∀ v, e v = (v.proj, riemannianExp (I X) X.M v.proj v.2)) ∧
      ∀ x, zeroSection X.E (TangentSpace (I X)) x ∈ e.source} := by
  apply Classical.choice
  classical
  have : Nonempty X.M := X.inhabited
  have : Nonempty (TX X) := ⟨zeroSection X.E (TangentSpace (I X)) X.inhabited.some⟩
  let F (z : TX X) : X.M × X.M := (z.proj, riemannianExp (I X) X.M z.proj z.2)
  obtain ⟨r, hr, W, hW, hsub, hN⟩ :=
    isCompact_univ.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball
      (I := I X) (M := X.M)
  let O : Set (TX X) := {z | z.proj ∈ W ∧ ‖z.2‖ < r}
  have : IsContinuousRiemannianBundle X.E (fun x : X.M => TangentSpace (I X) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I X) (n := ∞)
  have ho : IsOpen O := hW.norm_lt_bundle r
  have hl : IsLocalHomeomorphOn F O :=
    (TauCeti.Manifold.isLocalDiffeomorphOn_prodMk_proj_riemannianExp
      (fun q h => (hN q h).subset_expDomain) (fun q h => (hN q h).isLocalDiffeomorphOn)).isLocalHomeomorphOn
  have hi : InjOn F O := TauCeti.Manifold.injOn_prodMk_proj_riemannianExp fun q h => (hN q h).injOn
  have hop : IsOpenMap (O.domRestrict F) := by
    intro s hs
    rw [show O.domRestrict F '' s = F '' (Subtype.val '' s) from image_comp ..]
    exact (hl.mono (image_subset_iff.mpr fun x _ => x.prop)).isOpen_image
      (ho.isOpenMap_subtype_val _ hs)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict hi.toPartialEquiv hl.continuousOn hop ho
  have he (v : TX X) : e v = F v := rfl
  have h0 (x : X.M) : (zeroSection X.E (TangentSpace (I X)) x) ∈ e.source := by
    refine ⟨hsub (mem_univ x), ?_⟩
    convert hr using 1; exact norm_zero
  exact ⟨⟨e,he,h0⟩⟩

abbrev normalDomain := (normalChart X).val.target

theorem diagonal_subset_normalDomain : diagonal X.M ⊆ normalDomain X := by
  rintro ⟨x,y⟩ (rfl : x = y)
  simpa [(normalChart X).prop.1, zeroSection] using
    (normalChart X).val.map_source ((normalChart X).prop.2 x)

def normalLog : C(normalDomain X, TX X) :=
  ⟨fun u => (normalChart X).val.symm u.val,
    continuousOn_iff_continuous_domRestrict.mp (normalChart X).val.continuousOn_symm⟩

theorem normalLog_exp (u : normalDomain X) :
    ((normalLog X u).proj, riemannianExp (I X) X.M (normalLog X u).proj (normalLog X u).2) = u.val :=
  ((normalChart X).prop.1 _).symm.trans ((normalChart X).val.right_inv u.prop)

theorem normalLog_diag (x : X.M) :
    normalLog X ⟨(x,x),diagonal_subset_normalDomain X rfl⟩ = zeroSection X.E (TangentSpace (I X)) x := by
  let v := zeroSection X.E (TangentSpace (I X)) x
  have he : (normalChart X).val v = (x,x) := by simp [(normalChart X).prop.1,v,zeroSection]
  change (normalChart X).val.symm (x,x) = v
  exact (congrArg _ he.symm).trans ((normalChart X).val.left_inv ((normalChart X).prop.2 x))

theorem normalLog_ne_zero (u : normalDomain X) (hu : u.val ∉ diagonal X.M) : (normalLog X u).2 ≠ 0 := by
  intro hz
  apply hu
  have he := normalLog_exp X u
  rw [hz, riemannianExp_zero] at he
  exact he ▸ rfl

theorem logarithm_exists :
    ∃ U : Set (X.M × X.M), IsOpen U ∧ diagonal X.M ⊆ U ∧
      ∃ log : C(U, TX X), ∀ x, x.val ∉ diagonal X.M → (log x).2 ≠ 0 :=
  ⟨_,(normalChart X).val.open_target,diagonal_subset_normalDomain X,normalLog X,normalLog_ne_zero X⟩

/-- The diagonal class with integral coefficients in positive dimension; the normal
coordinate is the tangent at the first point pointing to the second point. -/
def integral {n : ℕ} (hd : X.dim = n+1) :
    (TopCat.of (X.M × X.M)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (n+1) := by
  classical
  let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
  have : LocallyPathConnectedSpace X.M := ChartedSpace.locallyPathConnectedSpace X.E X.M
  let V := fun x : X.M => TangentSpace (I X) x
  let o : VectorBundleOrientation X.E V (Fin (n+1)) :=
    (VectorBundleOrientation.nonempty_of_simplyConnectedSpace (by simp [← hd])).some
  let U := normalDomain X
  let K : Set (TopCat.of (X.M × X.M)) := diagonal X.M
  let f : TopPair.interPair U Kᶜ ⟶ thomPair X.E V :=
    thomPairMapOfNeZero (S := Subtype.val ⁻¹' K) (normalLog X) (normalLog_ne_zero X)
  letI := TopPair.isIso_singularCohomologyMap_excisionMap_of_isClosed_subset
    (X := TopCat.of (X.M × X.M)) (U := U) Z ℤ Z (normalChart X).val.open_target (isClosed_diagonal : IsClosed K)
      (diagonal_subset_normalDomain X) (n+1)
  exact (TopPair.ofSubset Kᶜ).singularCohomologyπ Z ℤ Z (n+1)
    (inv (TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z)
      (TopPair.excisionMap U Kᶜ) (n+1)) (TopPair.singularCohomologyMap f _ (o.thomClass hd)))

/-- In dimension zero the connected base is a point, with diagonal class the unit. -/
def kernel : Cohomology (X.M × X.M) X.dim := by
  generalize hd : X.dim = n
  cases n with
  | zero => exact (cupUnit _) 0
  | succ k => exact Chern.rationalizeClass _ (integral X hd)

end Diagonal
end CartanDetection
