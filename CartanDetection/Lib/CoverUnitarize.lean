module
public import CartanDetection.Lib.CoverCharacters
public import CartanDetection.Lib.TorusProjection
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.RepresentationTheory.Compact.UnitaryModel
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Analysis.Matrix.EuclideanLin

/-! Integration of irreducible Lie algebra representations of the spin cover **without** an
invariant Hermitian form.

The group homomorphism `ρ (exp w) := exp (d w)` of `CoverIntegration` (well-definedness,
multiplicativity, continuity, extension by the central sign) never uses skewness of `d`; only the
final unitarity check does. We therefore assemble the continuous homomorphism on an arbitrary
finite-dimensional inner product space, unitarise it by Haar averaging
(`ContRepresentation.exists_isUnitary_congr`), and transport the differential. For a plain
finite-dimensional complex vector space with a basis `v`, the period conditions are stated for the
matrix exponential of `LinearMap.toMatrix v v (d w)`. -/
@[expose] public section
noncomputable section
namespace CartanDetection
namespace CoverUnitarize
open Manifold TauCeti TauCeti.Lie NormedSpace Function Set Filter ExponentialGraph
open CoverIntegration CoverCharacters
open scoped Manifold ContDiff Topology
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance] finiteDimensional_lie

section General
variable {U : CompactLie}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **Integration with a central sign, without skewness.** As
`CoverIntegration.integrate_of_countable`, but no invariant Hermitian form is assumed: the
integrated representation is unitarised by Haar averaging, and the carrier is identified with `W`
through a continuous linear equivalence intertwining the differential with `d`. -/
theorem integrate_of_countable' (d : U.E →ₗ[ℝ] (W →L[ℂ] W))
    (hbr : ∀ a b, d (groupBracket U a b) = d a * d b - d b * d a)
    (z : U.G) (hzc : ∀ g, z * g = g * z) (hzz : z * z = 1)
    (hcomp : ∀ g : U.G, g ∈ connectedComponent (1 : U.G) ∨ z * g ∈ connectedComponent (1 : U.G))
    (hint : ∀ w, mulInvariantExp (I := model U.E) (G := U.G) w = 1 → exp (d w) = 1)
    (hz : ∀ w, mulInvariantExp (I := model U.E) (G := U.G) w = z → exp (d w) = -1)
    (hcount : {u : (W →L[ℂ] W)ˣ | ((1 : U.G), u) ∈ Subgroup.closure
      (Set.range fun w : U.E => (mulInvariantExp (I := model U.E) (G := U.G) w, expUnit (d w)))}.Countable) :
    ∃ ρ : UnitaryRep U, ρ.act z = -1 ∧ ∃ e : W ≃L[ℂ] ρ.V, ∀ w v, repD ρ w (e v) = e (d w v) := by
  let R := W →L[ℂ] W
  let ι := leftInvariantDerivationEquivGroupLieAlgebra (I := model U.E) (G := U.G)
    BoundarylessManifold.isInteriorPoint
  let δ := lieRepOf d hbr
  have hδ (x : LeftInvariantDerivation (model U.E) U.G) : δ x = d (ι x) := lieRepOf_apply d hbr x
  have hexp (x : LeftInvariantDerivation (model U.E) U.G) : lieExp x = mulInvariantExp (ι x) :=
    lieExp_eq_mulInvariantExp x
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (I := model U.E) (G := U.G)
  have hint' : ∀ x ∈ lieSubalgebraOfSubgroup (I := model U.E) T, lieExp x = 1 →
      expUnit (δ x) = 1 := fun x _ hx => Units.ext (by
    rw [expUnit_coe, hδ, Units.val_one]; exact hint _ (by rw [← hexp]; exact hx))
  have hzc' : z ∈ Subgroup.center U.G := Subgroup.mem_center_iff.mpr fun g => (hzc g).symm
  have hAd : ∀ g : U.G, ∃ u : Rˣ, (g, u) ∈ graphs U δ ⊤ := by
    intro g
    rcases hcomp g with hg | hg
    · obtain ⟨u, hu⟩ := exists_lift (d := δ) hg
      exact ⟨u, expGroup_le U δ hu⟩
    · obtain ⟨u, hu⟩ := exists_lift (d := δ) hg
      have h1 : (z, (1 : Rˣ)) ∈ graphs U δ ⊤ :=
        ⟨Subgroup.mem_top _, fun x => by
          rw [Ad_apply_eq_self_of_mem_center hzc']; simp⟩
      refine ⟨u, ?_⟩
      have := (graphs U δ ⊤).mul_mem h1 (expGroup_le U δ hu)
      rwa [Prod.mk_mul_mk, ← mul_assoc, hzz, one_mul, one_mul] at this
  have hrange : Set.range (pairExp U δ) =
      Set.range fun w : U.E => (mulInvariantExp (I := model U.E) (G := U.G) w, expUnit (d w)) := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨ι x, by simp only [pairExp, hexp, hδ]⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨x, rfl⟩ := ι.surjective w
      exact ⟨x, by simp only [pairExp, hexp, hδ]⟩
  have hcount' : (expKernel U δ).Countable := by
    refine hcount.mono fun u hu => ?_
    change ((1 : U.G), u) ∈ Subgroup.closure _
    rw [← hrange]; exact hu
  have hmul : ∀ x y w : LeftInvariantDerivation (model U.E) U.G,
      lieExp w = lieExp x * lieExp y → expUnit (δ w) = expUnit (δ x) * expUnit (δ y) :=
    fun x y w h => exp_mul hT hint' hAd hcount' h
  have hz' : ∀ w : LeftInvariantDerivation (model U.E) U.G, lieExp w = z → expUnit (δ w) = -1 :=
    fun x hx => Units.ext (by
      rw [expUnit_coe, hδ, Units.val_neg, Units.val_one]; exact hz _ (by rw [← hexp]; exact hx))
  let ρ0 := coverHom hmul hz' hzc hzz hcomp
  have hc : Continuous ρ0 := continuous_coverHom hmul hz' hzc hzz hcomp
  let act : U.G →* R := (Units.coeHom R).comp ρ0
  have hact (g : U.G) : act g = ((coverAct δ z g : Rˣ) : R) := rfl
  let π : _root_.ContRepresentation ℂ U.G W := .ofMonoidHom act
  have hπ (g : U.G) : π g = act g := rfl
  have hπc : Continuous π := Units.continuous_val.comp hc
  obtain ⟨u, hu⟩ := _root_.ContRepresentation.exists_isUnitary_congr π hπc
  let τ := ContinuousLinearEquiv.congr u π
  have hτc : Continuous τ := ContinuousLinearEquiv.continuous_congr u hπc
  have hsm : ContMDiff (model U.E) 𝓘(ℝ, W →L[ℂ] W) ∞ τ := by
    let r : U.G →* R := τ
    have hu' : Continuous r.toHomUnits := Units.isOpenEmbedding_val.continuous_iff.mpr hτc
    exact Units.contMDiff_val.comp
      (contMDiff_of_continuous_monoidHom (I := model U.E) (I' := model R) r.toHomUnits hu')
  let ρ : UnitaryRep U := { V := W, act := τ, unitary := hu.inner_map_map, smooth := hsm }
  have hτ (g : U.G) (x : W) : ρ.act g x = u (act g (u.symm x)) :=
    ContinuousLinearEquiv.congr_apply u π g x
  have hactz : act z = -1 := by
    rw [hact]
    have h1 := coverAct_z_mul hmul hz' hzz hcomp (1 : U.G)
    rw [mul_one, coverAct_one hmul] at h1
    rw [h1, Units.val_neg, Units.val_one]
  refine ⟨ρ, ?_, u, fun w v => ?_⟩
  · ext x
    rw [hτ, hactz]
    simp
  · have hd : HasDerivAt (fun t : ℝ => ρ.act (mulInvariantExp (I := model U.E) (G := U.G) (t • w)))
        (repD ρ w) 0 :=
      (ρ.smooth.mdifferentiable (by simp) 1).hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero w
    have h2 (t : ℝ) : act (mulInvariantExp (I := model U.E) (G := U.G) (t • w)) = exp (t • d w) := by
      obtain ⟨x, hx⟩ := ι.surjective (t • w)
      rw [← hx, ← hexp x, hact, coverAct_lieExp hmul, expUnit_coe, hδ, hx, map_smul]
    let ev (y : W) := ((ContinuousLinearMap.apply ℂ W y : (W →L[ℂ] W) →L[ℂ] W).restrictScalars ℝ)
    have h1 : HasDerivAt (fun t : ℝ => ρ.act (mulInvariantExp (I := model U.E) (G := U.G) (t • w)) (u v))
        (repD ρ w (u v)) 0 := (ev (u v)).hasFDerivAt.comp_hasDerivAt 0 hd
    have hpath : (fun t : ℝ => ρ.act (mulInvariantExp (I := model U.E) (G := U.G) (t • w)) (u v)) =
        fun t => u (exp (t • d w) v) := by
      funext t
      rw [hτ, h2, u.symm_apply_apply]
    rw [hpath] at h1
    have h3 : HasDerivAt (fun t : ℝ => exp (t • d w)) (d w) 0 := by
      simpa using hasDerivAt_exp_smul_const (d w) (0 : ℝ)
    have h4 : HasDerivAt (fun t : ℝ => u (exp (t • d w) v)) (u (d w v)) 0 :=
      (u.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        ((ev v).hasFDerivAt.comp_hasDerivAt 0 h3)
    exact h1.unique h4

end General

section Cover
variable {X : SymmetricSpace} (P : Presentation X)

/-- **Irreducible integration on an inner product space, without skewness.** -/
theorem integrate_cover_irreducible_inner (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (d : (spinCover P).H.E →ₗ[ℝ] (W →L[ℂ] W))
    (hbr : ∀ a b, d (groupBracket (spinCover P).H a b) = d a * d b - d b * d a)
    (hint : ∀ w, mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w = 1 →
      NormedSpace.exp (d w) = 1)
    (hz : ∀ w, mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w =
      (spinCover P).z → NormedSpace.exp (d w) = -1)
    (hirr : ∀ S : Submodule ℂ W, (∀ a, ∀ v ∈ S, d a v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ ρ : UnitaryRep (spinCover P).H, ρ.act (spinCover P).z = -1 ∧
      ∃ e : W ≃L[ℂ] ρ.V, ∀ w v, repD ρ w (e v) = e (d w v) := by
  refine integrate_of_countable' d hbr _ (cover_z_mul_comm P) (cover_z_mul_self P)
    (cover_component P) hint hz ?_
  have htr : ∀ a b, traceFun d (groupBracket (spinCover P).H a b) = 0 := fun a b => by
    rw [traceFun_apply, hbr, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_mul,
      ContinuousLinearMap.toLinearMap_mul, map_sub, LinearMap.trace_mul_comm, sub_self]
  obtain ⟨χ, -, hχ⟩ := exists_character (traceFun d) htr (spinCover P).z
    (cover_z_mul_comm P) (cover_z_mul_self P) (cover_component P) (fun w hw => by
      change Complex.exp (LinearMap.trace ℂ W (d w : W →ₗ[ℂ] W)) = 1
      rw [← det_exp_op, hint w hw]
      simp)
  refine countable_of_twisted_commutant d hbr χ detUnits (fun w => ?_)
    (finite_detOne_commutant d hirr)
  apply Units.ext
  refine (?_ : _ = Complex.exp (traceFun d w)).trans (hχ w).symm
  rw [detUnits_apply, expUnit_coe, det_exp_op, traceFun_apply]

/-- **Integration of irreducible representations of the spin cover without an invariant form.**
`V` is a plain finite-dimensional complex vector space with a basis `v`; the period conditions are
stated for the matrix exponential of `d w` in the basis `v` (any basis gives equivalent conditions).
The result is a smooth unitary representation with central sign `-1`, together with a linear
equivalence `V ≃ ρ.V` intertwining its differential with `d`. -/
theorem integrate_cover_irreducible' (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] [DecidableEq ι] (v : Module.Basis ι ℂ V)
    (d : (spinCover P).H.E →ₗ[ℝ] Module.End ℂ V)
    (hbr : ∀ a b, d (groupBracket (spinCover P).H a b) = d a * d b - d b * d a)
    (hint : ∀ w, mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w = 1 →
      NormedSpace.exp (LinearMap.toMatrix v v (d w)) = 1)
    (hz : ∀ w, mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w =
      (spinCover P).z → NormedSpace.exp (LinearMap.toMatrix v v (d w)) = -1)
    (hirr : ∀ S : Submodule ℂ V, (∀ a, ∀ x ∈ S, d a x ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ ρ : UnitaryRep (spinCover P).H, ρ.act (spinCover P).z = -1 ∧
      ∃ e : V ≃ₗ[ℂ] ρ.V, ∀ w x, repD ρ w (e x) = e (d w x) := by
  let Wt := EuclideanSpace ℂ ι
  let j : V ≃ₗ[ℂ] Wt := v.equivFun.trans (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm
  let φ : Module.End ℂ V →ₐ[ℂ] (Wt →L[ℂ] Wt) :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toAlgHom.comp
      (LinearMap.toMatrixAlgEquiv v).toAlgHom
  have hφ (f : Module.End ℂ V) : φ f = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (LinearMap.toMatrix v v f) := rfl
  have hφj (f : Module.End ℂ V) (x : V) : φ f (j x) = j (f x) := by
    rw [hφ]
    change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (LinearMap.toMatrix v v f) (WithLp.toLp 2 (fun i => v.repr x i)) = _
    rw [Matrix.toEuclideanCLM_toLp]
    apply congrArg (WithLp.toLp 2)
    exact LinearMap.toMatrix_mulVec_repr v v f x
  let D : (spinCover P).H.E →ₗ[ℝ] (Wt →L[ℂ] Wt) := (φ.toLinearMap.restrictScalars ℝ).comp d
  have hD (w : (spinCover P).H.E) : D w = φ (d w) := rfl
  open scoped Matrix.Norms.L2Operator in
  have hexpD (w : (spinCover P).H.E) :
      NormedSpace.exp (D w) = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp (LinearMap.toMatrix v v (d w))) := by
    rw [hD, hφ]
    let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
    exact (NormedSpace.map_exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ))
      Matrix.continuous_toEuclideanCLM _).symm
  obtain ⟨ρ, hρz, e, he⟩ := integrate_cover_irreducible_inner P Wt D
    (fun a b => by rw [hD, hbr, map_sub, map_mul, map_mul]; rfl)
    (fun w hw => (hexpD w).trans (by rw [hint w hw, map_one]))
    (fun w hw => (hexpD w).trans (by rw [hz w hw, map_neg, map_one]))
    (fun S hS => by
      let S' := S.comap j.toLinearMap
      have hS' : ∀ a, ∀ x ∈ S', d a x ∈ S' := fun a x hx => by
        change j (d a x) ∈ S
        rw [← hφj]; exact hS a _ hx
      have hmem (y : Wt) : y ∈ S ↔ j.symm y ∈ S' := by
        change _ ↔ j (j.symm y) ∈ S
        rw [j.apply_symm_apply]
      rcases hirr S' hS' with h | h
      · left
        rw [Submodule.eq_bot_iff]
        intro y hy
        rw [hmem, h, Submodule.mem_bot] at hy
        simpa using congrArg j hy
      · right
        rw [Submodule.eq_top_iff']
        intro y
        rw [hmem, h]; exact Submodule.mem_top)
  refine ⟨ρ, hρz, j.trans e.toLinearEquiv, fun w x => ?_⟩
  change repD ρ w (e (j x)) = e (j (d w x))
  rw [he, ← hφj]
  rfl

end Cover

end CoverUnitarize
end CartanDetection
