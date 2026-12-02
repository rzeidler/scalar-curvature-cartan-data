module
public import CartanDetection.Lib.RegularCentralizer
public import CartanDetection.Lib.AdjointWalls
public import CartanDetection.Lib.NormalizedRoots
public import CartanDetection.Lib.RadialOrbit

/-! Along a single restricted-root wall there is an extra *fixed-group*
infinitesimal stabilizer, common to the entire wall. A root plane is fixed
by all the doubled exponentials on the wall. The involution interchanges
the two signs of a nonzero restricted frequency: projecting to its plus
space (or bracketing the minus projection with a radial direction) gives
a stabilizer that does not centralize the whole flat. -/
@[expose] public section
noncomputable section
namespace CartanDetection.ToralCartan
open Manifold TauCeti TauCeti.Lie LieAlgebra Module TensorProduct
open scoped Manifold ContDiff TensorProduct

private theorem fixed_witness {E : Type} [AddCommGroup E] [Module ℝ E] (V : Submodule ℝ E)
    (a s : E →ₗ[ℝ] E) (ha : ∀ v ∈ V, a v ∈ V) (hs : ∀ v ∈ V, s v ∈ V)
    (inv : Function.Involutive s) (anti : ∀ v, s (a v) = -a (s v)) {y : E} (hy : y ∈ V)
    (hn : a (a y) ≠ 0) : ∃ z ∈ V, s z = z ∧ a z ≠ 0 := by
  by_cases e : a (y + s y) = 0
  · refine ⟨a (y-s y),ha _ (V.sub_mem hy (hs _ hy)),?_,?_⟩
    · rw [anti,map_sub,map_sub,inv y,map_sub]; abel
    · intro h
      have h' := congrArg a e
      simp only [map_add,map_zero] at h'
      simp only [map_sub] at h
      apply hn
      have : (2:ℝ) • a (a y) = 0 := by rw [two_smul,sub_eq_zero.mp h]; simpa [← sub_eq_zero.mp h] using h'
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  · exact ⟨y+s y,V.add_mem hy (hs _ hy),by rw [map_add,inv y,add_comm],e⟩

variable (U : CompactLie)
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "L" => LeftInvariantDerivation (model U.E) U.G
local notation "LC" => ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G)
variable (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)

theorem lieMap_involutive (inv : Function.Involutive s) : Function.Involutive (lieMap s) := by
  have e : s.comp s = ContMDiffMonoidMorphism.id := DFunLike.ext _ _ fun g => by simp [inv g]
  intro x
  have he := congrArg (fun f => lieMap f x) e
  simpa [lieMap_comp,lieMap_id] using he

variable [FiniteDimensional ℝ (LeftInvariantDerivation (model U.E) U.G)]
    [IsKilling ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G))]
    (H : LieSubalgebra ℝ (LeftInvariantDerivation (model U.E) U.G)) [H.IsCartanSubalgebra] [IsLieAbelian H]
    (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation (model U.E) U.G))
    (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant (LeftInvariantDerivation (model U.E) U.G))
local notation "PN" => normalizedSystem H B hs hp hi

/-- On any collection of negative toral elements resonant for one root,
a single additional angular direction fixes every doubled exponential. -/
theorem common_wall_stabilizer (inv : Function.Involutive s) (Q : Set H) (i : (complexSub H).root)
    (hQ : ∀ x ∈ Q, lieMap s x.val = -x.val ∧ ∃ k : ℤ, 2 * (PN).root' i x = k)
    (u : H) (hu : lieMap s u.val = -u.val) (hn : (PN).root' i u ≠ 0) :
    ∃ y : L, lieMap s y = y ∧ ⁅u.val,y⁆ ≠ 0 ∧
      ∀ x ∈ Q, Ad (I := model U.E) (lieExp ((2 : ℝ) • x.val)) y = y := by
  let g (x : H) := lieExp ((2 : ℝ) • x.val)
  let V : Submodule ℝ L := ⨅ x : Q, ((Ad (I := model U.E) (g x.val)).toLinearMap - LinearMap.id).ker
  have mem (y : L) : y ∈ V ↔ ∀ x ∈ Q, Ad (I := model U.E) (g x) y = y := by simp [V,sub_eq_zero]
  let A := ad ℝ L u.val
  have ha (v : L) (hv : v ∈ V) : A v ∈ V := by
    apply (mem _).mpr; intro x hx
    change Ad _ ⁅u.val,v⁆ = ⁅u.val,v⁆
    rw [LieEquiv.map_lie,(mem v).mp hv x hx,Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero (LieSubalgebra.lie_eq_zero_of_mem x.prop u.prop)]
  have hS (v : L) (hv : v ∈ V) : lieMap s v ∈ V := by
    apply (mem _).mpr; intro x hx
    have he := congrArg (lieMap s) ((mem _).mp hv x hx)
    rw [Helgason.map_Ad] at he
    have hg : s (g x) = (g x)⁻¹ := by simp [g,map_lieExp,map_smul,(hQ x hx).1,smul_neg,lieExp_neg]
    rw [hg,Ad_inv] at he
    exact ((Ad (I := model U.E) (g x)).symm_apply_eq.mp he).symm
  obtain ⟨z,hz,hne⟩ := i.val.exists_ne_zero
  have hzQ (x : H) (hx : x ∈ Q) : complexAd U (g x) z = z := by
    have h := complexAd_weight U H ((2 : ℝ) • x) i.val hz
    have hk := (doubled_resonance_iff U H B hs hp hi i x).mpr (hQ x hx).2
    rwa [Complex.exp_eq_one_iff.mpr hk,one_smul] at h
  have hR : realPart L z ∈ V := (mem _).mpr fun x hx => by simpa [complexAd] using congrArg (realPart L) (hzQ x hx)
  have hI : imaginaryPart L z ∈ V := (mem _).mpr fun x hx => by simpa [complexAd] using congrArg (imaginaryPart L) (hzQ x hx)
  let c := i.val (torusReal H u)
  have hc : c ≠ 0 := fun he => hn ((root_zero_iff U H B hs hp hi i u).mp he)
  have he : A.baseChange ℂ z = c • z := (ad_baseChange U u.val z).trans (IsKilling.lie_eq_smul_of_mem_rootSpace hz (torusReal H u))
  have nn : A.baseChange ℂ (A.baseChange ℂ z) ≠ 0 := by rw [he,map_smul,he,smul_smul]; exact smul_ne_zero (mul_ne_zero hc hc) hne
  have ex : ∃ y ∈ V, A (A y) ≠ 0 := by
    by_contra! nh
    exact nn (complexification_ext (by simpa using nh _ hR) (by simpa using nh _ hI))
  obtain ⟨y,hy,hy'⟩ := ex
  obtain ⟨v,hv,hσ,hv'⟩ := fixed_witness V A (lieMap s).toLinearMap ha hS (lieMap_involutive U s inv)
    (fun v => by change lieMap s ⁅u.val,v⁆ = _; rw [LieHom.map_lie,hu,neg_lie]; rfl) hy hy'
  exact ⟨v,hσ,hv',(mem v).mp hv⟩

end CartanDetection.ToralCartan
