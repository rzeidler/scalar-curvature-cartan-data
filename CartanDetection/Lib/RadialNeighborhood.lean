module
public import CartanDetection.Lib.RadialOrbit
public import CartanDetection.Lib.PolarCoordinates
public import TauCeti.Geometry.Lie.Exponential.LocalInverse
public import CartanDetection.Lib.RadialTorus

/-! Near the origin of the full fixed-group quotient, the polar map on an
arbitrarily small radial neighbourhood covers a neighbourhood. The logarithm
of `g s(g)⁻¹` is negative for small `g`, and halving it gives a representative
of `gK`. Compactness keeps its conjugated radial representative small. -/
@[expose] public section
noncomputable section
open Set Filter Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff Topology
namespace CartanDetection.Helgason
variable (U : CompactLie) (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold
local instance : FiniteDimensional ℝ (LieU U) := finiteDimensional_leftInvariantDerivation
  (ContMDiffMul.isInteriorPoint (I := model U.E) (n := ∞) (by simp) (1 : U.G))

abbrev tangentCoords : LieU U ≃ₗ[ℝ] U.E :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := model U.E) (n := ∞) (by simp) (1 : U.G))).toLinearEquiv

def radialDirections := (radialSpace U s).map (tangentCoords U).toLinearMap

theorem radialDirections_negative (v : radialDirections U s) :
    mfderiv (model U.E) (model U.E) s 1 v.val = -v.val := by
  obtain ⟨u,hu,he⟩ := v.prop
  change tangentCoords U u = v.val at he
  rw [← he]
  have h := (leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap s u).symm
  exact h.trans ((congrArg (tangentCoords U) ((radialSpace_maximal U s).prop.1 _ hu)).trans ((tangentCoords U).map_neg u))

def cartanLog (g : U.G) : LieU U := lieLog (I := model U.E) (g*(s g)⁻¹)

theorem tendsto_cartanLog : Tendsto (cartanLog U s) (𝓝 1) (𝓝 0) := by
  have h := (contMDiffAt_lieLog_one (I := model U.E) (G := U.G)).continuousAt
  rw [ContinuousAt,lieLog_one] at h
  apply h.comp
  have hc : Continuous (fun g : U.G => g*(s g)⁻¹) := continuous_id.mul s.contMDiff_toFun.continuous.inv
  simpa using hc.tendsto 1

theorem eventually_halfLog (inv : Function.Involutive s) : ∀ᶠ g in 𝓝 (1 : U.G),
    let v := (1/2 : ℝ) • cartanLog U s g
    lieMap s v = -v ∧ (QuotientGroup.mk (lieExp v) : U.G ⧸ fixed U s) = QuotientGroup.mk g := by
  let x := cartanLog U s
  have ht : Tendsto (fun g : U.G => g*(s g)⁻¹) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun g : U.G => g*(s g)⁻¹) := continuous_id.mul s.contMDiff_toFun.continuous.inv
    simpa using hc.tendsto 1
  have he : ∀ᶠ g in 𝓝 1, lieExp (x g) = g*(s g)⁻¹ := ht.eventually (eventually_lieExp_lieLog (I := model U.E))
  have hm : Tendsto (fun g => lieMap s (x g)) (𝓝 1) (𝓝 0) := by
    have h := (lieMap s).toLinearMap.continuous_of_finiteDimensional.tendsto 0
    rw [map_zero] at h
    exact h.comp (tendsto_cartanLog U s)
  have hn := eventuallyEq_of_tendsto_of_lieExp_eventuallyEq hm (by simpa using (tendsto_cartanLog U s).neg) (g := fun g => -x g) (by
    filter_upwards [he] with g hg
    rw [← map_lieExp,lieExp_neg,hg,map_mul,map_inv,inv,mul_inv_rev,inv_inv])
  filter_upwards [hn,he] with g hneg he
  let v := (1/2 : ℝ) • x g
  have hv : lieMap s v = -v := by change lieMap s ((1/2 : ℝ) • x g) = _; rw [map_smul,hneg,smul_neg]
  refine ⟨hv,QuotientGroup.eq.mpr ?_⟩
  change s ((lieExp v)⁻¹ * g) = (lieExp v)⁻¹ * g
  rw [map_mul,map_inv,map_lieExp,hv,lieExp_neg,inv_inv]
  have hsq : lieExp v * lieExp v = g*(s g)⁻¹ := by
    change lieExp ((1/2 : ℝ) • x g) * lieExp ((1/2 : ℝ) • x g) = _
    rw [← lieExp_add_smul]; norm_num; exact he
  exact (eq_inv_mul_iff_mul_eq.mpr (by rw [← mul_assoc,hsq,inv_mul_cancel_right]))

/-- Uniform smallness over all conjugators; it is not necessary to choose one
continuously as the group element tends to the identity. -/
theorem eventually_Ad_small {O : Set U.E} (hO : O ∈ 𝓝 0) : ∀ᶠ x : LieU U in 𝓝 0,
    ∀ k : U.G, tangentCoords U (Ad k x) ∈ O := by
  have hc : Continuous (fun p : U.G × LieU U => tangentCoords U (Ad p.1 p.2)) :=
    (tangentCoords U).toLinearMap.continuous_of_finiteDimensional.comp (contMDiff_Ad_apply (I := model U.E)).continuous
  have e := isClosedMap_snd_of_compactSpace (X := U.G) (Y := LieU U) |>.eventually_nhds_fiber
    (p := fun z => tangentCoords U (Ad z.1 z.2) ∈ O) 0 (fun z hz => hc.continuousAt (by change z.2 = 0 at hz; simp [hz,hO]))
  filter_upwards [e] with x hx k
  exact hx (k,x) rfl

theorem polar_nhds_origin (inv : Function.Involutive s) {W : Set (radialDirections U s)}
    (hW : W ∈ 𝓝 0) : (polar U s (radialDirections U s)) '' (univ ×ˢ W) ∈ 𝓝 (Origin U s) := by
  let a := radialDirections U s
  obtain ⟨O,hO,hsub⟩ := (mem_nhds_subtype (a : Set U.E) (0 : a) W).mp hW
  change O ∈ 𝓝 (0 : U.E) at hO
  have ht : Tendsto (fun g => (1/2 : ℝ) • cartanLog U s g) (𝓝 1) (𝓝 0) := by
    simpa using (tendsto_cartanLog U s).const_smul (1/2 : ℝ)
  rw [← (QuotientGroup.isOpenQuotientMap_mk (N := fixed U s)).map_nhds_eq 1,Filter.mem_map]
  filter_upwards [eventually_halfLog U s inv, ht.eventually (eventually_Ad_small U hO)] with g hg hs
  let v := (1/2 : ℝ) • cartanLog U s g
  obtain ⟨k,hk,hr⟩ := exists_fixed_Ad_mem_radial U s v hg.1
  let w : a := ⟨tangentCoords U (Ad k v),⟨_,hr,rfl⟩⟩
  let k' : fixed U s := (⟨k,hk⟩ : fixed U s)⁻¹
  refine ⟨(QuotientGroup.mk k',w),⟨mem_univ _,hsub (hs k)⟩,?_⟩
  rw [(polarData U s a).prop]
  have hex : expV U w.val = lieExp (Ad k v) := by
    rw [lieExp_eq_mulInvariantExp]; exact congrArg (expV U) (leftInvariantDerivationLieEquivGroupLieAlgebra_apply _ _)
  rw [hex,← conj_lieExp]
  change QuotientGroup.mk (k⁻¹ * (k * lieExp v * k⁻¹)) = _
  rw [mul_assoc k,inv_mul_cancel_left,QuotientGroup.mk_mul_of_mem _ (show k⁻¹ ∈ fixed U s from k'.prop)]
  exact hg.2

end CartanDetection.Helgason
