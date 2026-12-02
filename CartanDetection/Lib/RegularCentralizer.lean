module
public import CartanDetection.Lib.AdjointWalls
public import CartanDetection.Lib.CorootPeriods
public import CartanDetection.Lib.NormalizedRoots

/-! Off the affine root walls the Lie centralizer of the doubled toral
exponential is exactly the centralizer of the entire radial subspace. On a
wall the individual root space is fixed by every doubled exponential there.
These statements use the same turns normalization as the closed-cell bound. -/
@[expose] public section
noncomputable section
namespace CartanDetection.ToralCartan
open Manifold TauCeti TauCeti.Lie LieAlgebra Module TensorProduct
open scoped Manifold ContDiff TensorProduct
variable (U : CompactLie)
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "L" => LeftInvariantDerivation (model U.E) U.G
local notation "LC" => ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G)
variable [FiniteDimensional ℝ (LeftInvariantDerivation (model U.E) U.G)]
    [IsKilling ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G))]
    (H : LieSubalgebra ℝ (LeftInvariantDerivation (model U.E) U.G)) [H.IsCartanSubalgebra] [IsLieAbelian H]
local notation "W" => LieModule.Weight ℂ (complexSub H) LC

theorem bracket_zero_iff (u : H) (z : L) : ⁅u.val,z⁆ = 0 ↔
    ∀ χ : W, genWeightSpaceProjection ℂ (complexSub H) LC χ (1 ⊗ₜ[ℝ] z) ≠ 0 → χ (torusReal H u) = 0 := by
  let f := (LinearMap.id : LC →ₗ[ℂ] LC) + (ad ℝ L u.val).baseChange ℂ
  have hh (χ : W) (w : LC) (hw : w ∈ rootSpace (complexSub H) χ) : f w = (1+χ (torusReal H u)) • w := by
    simp only [f,LinearMap.add_apply,LinearMap.id_apply,ad_baseChange,add_smul,one_smul]
    rw [← IsKilling.lie_eq_smul_of_mem_rootSpace hw]; rfl
  have h := diagonal_fixed_iff U H f _ hh ((1 : ℂ) ⊗ₜ[ℝ] z)
  simp only [f,LinearMap.add_apply,LinearMap.id_apply,LinearMap.baseChange_tmul,ad_apply,add_eq_left] at h
  rw [← h]
  exact ⟨fun e => by rw [e,TensorProduct.tmul_zero],fun e => by simpa using congrArg (realPart L) e⟩

variable (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation (model U.E) U.G))
    (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant (LeftInvariantDerivation (model U.E) U.G))
local notation "PN" => normalizedSystem H B hs hp hi
local notation "τ" => (2 * (Real.pi : ℂ) * Complex.I)

/-- Equality and resonance tests for a complex root evaluated on the compact real form. -/
theorem root_zero_iff (i : (complexSub H).root) (x : H) : i.val (torusReal H x) = 0 ↔ (PN).root' i x = 0 := by
  change (IsKilling.rootSystem (complexSub H)).root i (torusReal H x) = _ ↔ _
  rw [root_turns H B hs hp hi]; simp [Real.pi_ne_zero]

theorem doubled_resonance_iff (i : (complexSub H).root) (x : H) :
    (∃ k : ℤ, i.val (torusReal H ((2 : ℝ) • x)) = k * τ) ↔ ∃ k : ℤ, 2 * (PN).root' i x = k := by
  change (∃ k : ℤ, (IsKilling.rootSystem (complexSub H)).root i _ = _) ↔ _
  rw [root_turns H B hs hp hi]; simp [Real.pi_ne_zero]; apply exists_congr; intro k
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast] using
    (Complex.ofReal_inj (z := 2 * (PN).root' i x) (w := (k : ℝ)))

theorem regular_centralizer (a : Submodule ℝ H) (x : a)
    (hreg : ∀ i : (complexSub H).root, (∃ k : ℤ, 2 * (PN).root' i x.val = k) →
             ∀ u : a, (PN).root' i u.val = 0) (z : L) :
    Ad (I := model U.E) (lieExp ((2 : ℝ) • x.val.val)) z = z ↔ ∀ u : a, ⁅u.val.val,z⁆ = 0 := by
  rw [show (2 : ℝ) • x.val.val = ((2 : ℝ) • x.val).val from rfl, fixed_exp_iff U H]
  constructor
  · intro h u; apply (bracket_zero_iff U H u.val z).mpr
    intro χ hχ
    by_cases h0 : χ.IsZero
    · exact congrFun h0.eq _
    · let i : (complexSub H).root := ⟨χ,by simpa using h0⟩
      exact (root_zero_iff U H B hs hp hi i u.val).mpr
        (hreg i ((doubled_resonance_iff U H B hs hp hi i x.val).mp (h χ hχ)) u)
  · intro h χ hχ
    have hz := (bracket_zero_iff U H ((2 : ℝ) • x.val) z).mp (h ((2 : ℝ) • x)) χ hχ
    exact ⟨0,by simpa using hz⟩

end CartanDetection.ToralCartan
