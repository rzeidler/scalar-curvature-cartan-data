module
public import CartanDetection.Lib.UnitaryIntegration
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
public import TauCeti.Algebra.Lie.HighestWeight.Verma
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Realize dominant highest-weight modules in smooth unitary coordinates on
the group itself. Irreducibility is asserted for invariant complex vector
subspaces of the group action, not only for Lie submodules. -/
@[expose] public section
noncomputable section
namespace CartanDetection.UnitaryIntegration
open Manifold TauCeti TauCeti.Lie TensorProduct Module LieAlgebra
open scoped ContDiff Manifold TensorProduct
variable (U : CompactLie) [SimplyConnectedSpace U.G]
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "L" => LeftInvariantDerivation (model U.E) U.G
local notation "LC" => ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G)

abbrev GroupIrreducible (ρ : UnitaryRep U) := ∀ W : Submodule ℂ ρ.V,
    (∀ g, ∀ v ∈ W, ρ.act g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Differentiate a group-invariant subspace by projecting the orbit curve
onto any linear complement. The projected curve vanishes identically. -/
theorem invariant_derivative (ρ : UnitaryRep U) (W : Submodule ℂ ρ.V) (hW : ∀ g, ∀ v ∈ W, ρ.act g v ∈ W)
    (x : L) {v : ρ.V} (hv : v ∈ W) : differential U ρ x v ∈ W := by
  obtain ⟨N,hN⟩ := W.exists_isCompl
  let f := (N.projection W hN.symm).toContinuousLinearMap.restrictScalars ℝ
  have hker (w : ρ.V) : f w = 0 ↔ w ∈ W := Submodule.projection_apply_eq_zero_iff hN.symm
  apply (hker _).mp
  let ev := ((ContinuousLinearMap.apply ℂ ρ.V v : ρ.toHermitianSpace.Op →L[ℂ] ρ.V).restrictScalars ℝ)
  let g (t : ℝ) := mulInvariantExp (I := model U.E) (G := U.G) (t • velocity U x)
  have hd := ρ.smooth.mdifferentiable (by simp) 1 |>.hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero (velocity U x)
  have h : HasDerivAt (fun t => f (ρ.act (g t) v)) (f (differential U ρ x v)) 0 :=
    (f.comp ev).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [show (fun t => f (ρ.act (g t) v)) = fun _ => 0 from funext fun t => (hker _).mpr (hW (g t) _ hv)] at h
  exact h.unique (hasDerivAt_const _ _)

variable {M : Type} [AddCommGroup M] [Module ℂ M]
  [LieRingModule (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G)) M]
  [LieModule ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G)) M]
  [hirr : LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G)) M]

include hirr in
theorem irreducible_of_realization (ρ : UnitaryRep U) (e : M ≃ₗ[ℂ] ρ.V)
    (h : ∀ x : L, ∀ v, differential U ρ x (e v) = e ⁅(1:ℂ) ⊗ₜ[ℝ] x,v⁆) : GroupIrreducible U ρ := by
  intro W hW
  let N := W.comap e.toLinearMap
  have real_stable (x : L) (v : M) (hv : v ∈ N) : ⁅(1:ℂ) ⊗ₜ[ℝ] x,v⁆ ∈ N := by
    change e _ ∈ W; rw [← h]; exact invariant_derivative U ρ W hW x hv
  let Z : LieSubmodule ℂ LC M := { N with
    lie_mem := fun {a v} hv => by
      obtain ⟨x,y,rfl⟩ := exists_one_tmul_add_I_tmul a
      rw [add_lie,show Complex.I ⊗ₜ[ℝ] y = Complex.I • ((1:ℂ) ⊗ₜ[ℝ] y) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],smul_lie Complex.I ((1:ℂ) ⊗ₜ[ℝ] y) v]
      exact N.add_mem (real_stable x v hv) (N.smul_mem _ (real_stable y v hv)) }
  rcases IsSimpleOrder.eq_bot_or_eq_top Z with he|he
  · left; apply eq_bot_iff.mpr; intro y hy; obtain ⟨v,rfl⟩ := e.surjective y
    have hv : v ∈ Z := hy; rw [he] at hv; exact (congrArg e (show v = 0 from hv)).trans e.map_zero
  · right; apply top_unique; intro y _; obtain ⟨v,rfl⟩ := e.surjective y
    exact (show v ∈ Z from he ▸ LieSubmodule.mem_top v)

section Highest
variable [FiniteDimensional ℝ (LeftInvariantDerivation (model U.E) U.G)] [IsKilling ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G))]
    (H : LieSubalgebra ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G))) [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base)

/-- A smooth unitary irreducible representation of the actual group with its
specified dominant irreducible Lie module and highest vector. -/
theorem dominant_rep (lam : Dual ℂ H) (hd : IsDominantIntegral b lam) :
    ∃ (ρ : UnitaryRep U) (e : irreducibleQuotient b lam ≃ₗ[ℂ] ρ.V), GroupIrreducible U ρ ∧
      (∀ x : L, ∀ v, differential U ρ x (e v) = e ⁅(1:ℂ) ⊗ₜ[ℝ] x,v⁆) ∧
      ∃ v : ρ.V, v ≠ 0 ∧ ∀ (x : L) (y : H), y.val = (1:ℂ) ⊗ₜ[ℝ] x → differential U ρ x v = lam y • v := by
  letI := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hd
  obtain ⟨ρ,e,he⟩ := realize U (irreducibleQuotient b lam)
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b lam
  refine ⟨ρ,e,irreducible_of_realization U ρ e he,he,e _,e.map_ne_zero_iff.mpr hv.ne_zero,fun x y hy => ?_⟩
  rw [he,← hy,hv.lie_eq_smul y,map_smul]

theorem fundamental_dominant (i : b.support) : IsDominantIntegral b (b.toCoweightBasis.coord i) := by
  classical
  apply isDominantIntegral_iff.mpr; intro j hj
  refine ⟨if i = ⟨j,hj⟩ then 1 else 0,?_⟩
  rw [← b.toCoweightBasis_apply ⟨j,hj⟩,Basis.coord_apply,Basis.repr_self]
  split_ifs with h <;> simp_all [Finsupp.single_apply,eq_comm]

end Highest
end CartanDetection.UnitaryIntegration
