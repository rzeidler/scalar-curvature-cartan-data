module
public import CartanDetection.Lib.RadialTorus
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Exponential.Classification

/-! The compact symmetric analogue of Hunt's maximum argument: every vector
in the minus eigenspace can be conjugated into the chosen maximal flat by a
fixed group element. No connectedness of the fixed group is assumed. -/
@[expose] public section
noncomputable section
open Set Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection.Helgason
variable (U : CompactLie) (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold
local instance : FiniteDimensional ℝ (LieU U) := finiteDimensional_leftInvariantDerivation
  (ContMDiffMul.isInteriorPoint (I := model U.E) (n := ∞) (by simp) (1 : U.G))

theorem map_Ad (g : U.G) (x : LieU U) : lieMap s (Ad g x) = Ad (s g) (lieMap s x) := by
  apply oneParameterSubgroup_injective (I := model U.E)
  ext t; obtain ⟨r,rfl⟩ := Multiplicative.ofAdd.surjective t
  rw [oneParameterSubgroup_apply,oneParameterSubgroup_apply,← map_smul,← map_lieExp,
    ← map_smul,← conj_lieExp,map_mul,map_mul,map_inv,map_lieExp,conj_lieExp,map_smul,map_smul]

/-- `Ad(K)` meets the flat on every orbit in the negative eigenspace. At a
maximum of `B(Ad(k)x,H)`, the commutator `Z = [Ad(k)x,H]` lies in the fixed
Lie algebra, so the variation by `exp(tZ)` stays in the maximization domain. -/
theorem exists_fixed_Ad_mem_radial (x : LieU U) (hx : lieMap s x = -x) :
    ∃ g : U.G, s g = g ∧ Ad (I := model U.E) g x ∈ radialSpace U s := by
  obtain ⟨Y,hY,reg⟩ := exists_regular_radial U s
  obtain ⟨B,_,hpos,hAd⟩ := exists_isSymm_bilinForm_Ad_invariant (I := model U.E) (G := U.G)
  have hinv := lieInvariant_of_isInvariantForm hAd
  let φ := LinearMap.toContinuousLinearMap (B.flip Y)
  have hc : Continuous (fun g : U.G => φ (Ad (I := model U.E) g x)) :=
    φ.continuous.comp ((contMDiff_Ad_apply (I := model U.E) (G := U.G)).continuous.comp
      (continuous_id.prodMk continuous_const))
  let K : Set U.G := {k | s k = k}
  have hK : IsClosed K := isClosed_eq s.contMDiff_toFun.continuous continuous_id
  obtain ⟨g,hg,hm⟩ := hK.isCompact.exists_isMaxOn ⟨1,map_one s⟩ hc.continuousOn
  let x' := Ad (I := model U.E) g x
  have hx' : lieMap s x' = -x' := by
    dsimp only [x']; rw [map_Ad,show s g = g from hg,hx,map_neg]
  let Z := ⁅x',Y⁆
  have hz : lieMap s Z = Z := by simp [Z,LieHom.map_lie,hx',(radialSpace_maximal U s).prop.1 _ hY]
  have hmax : IsLocalMax (fun t : ℝ => φ (Ad (I := model U.E) (lieExp (t • Z)) x')) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have hmem : lieExp (t • Z) * g ∈ K := by
      change s _ = _; rw [map_mul,map_lieExp,map_smul,hz,show s g = g from hg]
    simpa [x',Ad_mul] using hm hmem
  have hd := φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_Ad_lieExp_smul_apply_zero (I := model U.E) Z x')
  have zero : B ⁅Z,x'⁆ Y = 0 := by simpa [φ] using hmax.hasDerivAt_eq_zero hd
  have hh := hinv x' Z Y
  rw [← lie_skew,map_neg,LinearMap.neg_apply,zero,neg_zero] at hh
  exact ⟨g,hg,(reg x' hx').mp (by by_contra ne; exact (hpos Z ne).ne' (neg_eq_zero.mp hh.symm))⟩

end CartanDetection.Helgason
