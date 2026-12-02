module
public import CartanDetection.Lib.TwistedWeylDegree
public import CartanDetection.Lib.CoverCharacterFlag
public import CartanDetection.Lib.WeightTransgression
public import CartanDetection.Lib.TopIntegral
public import CartanDetection.Lib.RealClasses

/-! Integration on `G/T_K × T_K`: the top integral of `p₁^*b · p₂^*t` is a fixed multiple of the
top integral of `b`, and the pullback of a unit top class of `G` under the twisted Weyl map has
nonzero top integral. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem pullAlg_mem_realClosed (f : M → M') (hf : ContMDiff I I' ∞ f) {z : FormAlg I' M' ℂ}
    (hz : z ∈ realClosed) : pullAlg f hf z ∈ realClosed (I := I) (M := M) :=
  ⟨((pullAlg_mapAlg f hf conjC conjC_mul conjC_one z).symm.trans (congrArg (pullAlg f hf) hz.1)),
    ((pullAlg_dAlg f hf z).symm.trans ((congrArg (pullAlg f hf) hz.2).trans (map_zero _)))⟩

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A closed top form with nonzero integral for some orientation has nonzero top integral for
every orientation, also when its degree is only propositionally the dimension. -/
theorem topInt_ne_zero_of_integral_ne_zero (o : Manifold.Orientation I M (Fin (finrank ℝ E)))
    {k : ℕ} (hk : finrank ℝ E = k) (o' : Manifold.Orientation I M (Fin k))
    (τ : SmoothForm I M ℝ k) (hτ : τ ∈ closedForms I M k) (h : integralTopForm o' τ.1 ≠ 0) :
    topInt o (DirectSum.of _ k (closedClass τ)) ≠ 0 := by
  subst hk
  rw [topInt_of_same]
  exact classIntegral_ne_zero_of_ne_zero o o' (by rwa [classIntegral_closedClass o' hτ])

end General

/-- **Fubini substitute**, for arbitrary manifolds: if `f : M₃ → M₁`, `g : M₃ → M₂` and `t` is a
class on `M₂` of degree `j` with `dim M₁ + j = dim M₃`, then `b ↦ ∫ g^*t · f^*b` is a multiple
of the top integral on `M₁`. -/
theorem exists_product_const_general
    {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ ∞ M₁] [FiniteDimensional ℝ E₁] [BoundarylessManifold I₁ M₁] [T2Space M₁]
    [CompactSpace M₁] [ConnectedSpace M₁]
    {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ ∞ M₂] [FiniteDimensional ℝ E₂]
    {E₃ H₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    {I₃ : ModelWithCorners ℝ E₃ H₃} {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
    [IsManifold I₃ ∞ M₃] [FiniteDimensional ℝ E₃] [BoundarylessManifold I₃ M₃] [T2Space M₃]
    [CompactSpace M₃]
    (f : M₃ → M₁) (hf : ContMDiff I₃ I₁ ∞ f) (g : M₃ → M₂) (hg : ContMDiff I₃ I₂ ∞ g)
    (o₁ : Manifold.Orientation I₁ M₁ (Fin (finrank ℝ E₁)))
    (o₃ : Manifold.Orientation I₃ M₃ (Fin (finrank ℝ E₃))) {j : ℕ}
    (hd : finrank ℝ E₁ + j = finrank ℝ E₃) (t : deRhamCohomology I₂ M₂ j) :
    ∃ κ : ℝ, ∀ b : deRhamAlgebra I₁ M₁,
      topInt o₃ (pullback g hg (DirectSum.of _ j t) * pullback f hf b) = κ * topInt o₁ b := by
  classical
  let T := pullback g hg (DirectSum.of (deRhamCohomology I₂ M₂) j t)
  let Λ : deRhamAlgebra I₁ M₁ →ₗ[ℝ] ℝ :=
    (topInt o₃).comp ((LinearMap.mulLeft ℝ T).comp (pullback f hf))
  obtain ⟨κ, hκ⟩ := exists_eq_mul_classIntegral o₁
    (Λ.comp (DirectSum.lof ℝ ℕ (deRhamCohomology I₁ M₁) (finrank ℝ E₁)))
  refine ⟨κ, fun b => ?_⟩
  have key : ∀ k (x : deRhamCohomology I₁ M₁ k), k ≠ finrank ℝ E₁ →
      Λ (DirectSum.of _ k x) = 0 := by
    intro k x hk
    change topInt o₃ (pullback g hg (DirectSum.of _ j t) *
      pullback f hf (DirectSum.of _ k x)) = 0
    have e1 : pullback f hf (DirectSum.of _ k x) =
        DirectSum.of _ k (deRhamCohomology.map f hf k x) := DirectSum.lmap_of _ _ _
    have e2 : pullback g hg (DirectSum.of _ j t) =
        DirectSum.of _ j (deRhamCohomology.map g hg j t) := DirectSum.lmap_of _ _ _
    rw [e1, e2, DirectSum.of_mul_of]
    exact topInt_of_ne o₃ (by omega) _
  change Λ b = κ * topInt o₁ b
  conv_lhs => rw [← DirectSum.sum_support_of b]
  rw [map_sum, Finset.sum_eq_single (finrank ℝ E₁) (fun k _ hk => key k _ hk) (fun hn => by
    rw [DFinsupp.notMem_support_iff.mp hn, map_zero, map_zero])]
  exact hκ (b (finrank ℝ E₁))

variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "IT" => model (WeylBlock.torusModel P)
local notation "IN" => flagTorusModel P
local notation "dF" => finrank ℝ (FlagManifold.E P)
local notation "dT" => finrank ℝ (WeylBlock.torusModel P)
local notation "dN" => finrank ℝ (FlagManifold.E P × WeylBlock.torusModel P)

set_option maxHeartbeats 1000000 in
theorem torusPathConnected : PathConnectedSpace (TK P) :=
  (isotropyTorusCoordinates P).symm.toHomeomorph.pathConnectedSpace

set_option maxHeartbeats 2000000 in
instance torusConnected : ConnectedSpace (TK P) :=
  @PathConnectedSpace.connectedSpace _ _ (torusPathConnected P)

/-- **Fubini substitute** on `G/T_K × T_K`. -/
theorem exists_product_const (oF : Manifold.Orientation IF (Flag P) (Fin dF))
    (oN : Manifold.Orientation IN (Flag P × TK P) (Fin dN))
    (t : deRhamCohomology IT (TK P) dT) :
    ∃ κ : ℝ, ∀ b : deRhamAlgebra IF (Flag P),
      topInt oN (pullback Prod.snd (snd_smooth P) (DirectSum.of _ dT t) *
        pullback Prod.fst (fst_smooth P) b) = κ * topInt oF b :=
  exists_product_const_general Prod.fst (fst_smooth P) Prod.snd (snd_smooth P) oF oN
    (Module.finrank_prod (R := ℝ)).symm t

set_option maxHeartbeats 2000000 in
/-- The pullback of a unit top class of `G` under the twisted Weyl map has nonzero top
integral, for every orientation of `G/T_K × T_K`. -/
theorem topInt_pullback_twistedWeyl_ne_zero
    (oN' : Manifold.Orientation IN (Flag P × TK P) (Fin dN))
    {u : deRhamCohomology IG P.group.G (finrank ℝ P.group.E)} (hu : IsUnitTopClass u) :
    topInt oN' (pullback (twistedWeylMap P).val (twistedWeyl_smooth P)
      (DirectSum.of _ (finrank ℝ P.group.E) u)) ≠ 0 := by
  obtain ⟨o, φ, rfl, h1⟩ := hu
  have h2 : integralTopForm (oG P) φ.1.1 ≠ 0 := by
    have h := classIntegral_ne_zero_of_ne_zero (oG P) o
      (x := deRhamCohomology.mk IG _ φ) (by rw [classIntegral_mk, h1]; exact one_ne_zero)
    rwa [classIntegral_mk] at h
  have h3 := integral_mpullback_twistedWeyl_ne_zero P φ.1.isSmoothForm h2
  have hcl := mpullback_mem_closedForms (twistedWeylMap P).val (twistedWeyl_smooth P) φ.2
  have h4 := topInt_ne_zero_of_integral_ne_zero oN' (flagTorus_finrank P) (oN P)
    (SmoothForm.mpullback (twistedWeylMap P).val (twistedWeyl_smooth P) φ.1) hcl
    (by rw [SmoothForm.coe_mpullback]; exact h3)
  have e : deRhamCohomology.mk IG (finrank ℝ P.group.E) φ = closedClass φ.1 :=
    (closedClass_of_mem φ.2).symm
  rw [e, pullback_of_closedClass _ _ φ.2]
  exact h4

end CartanDetection
