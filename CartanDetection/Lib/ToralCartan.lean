module
public import CartanDetection.Lib.CompactSemisimple
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.Killing.BaseChange
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import CartanDetection.GeometryBase

/-! The Lie algebra of a genuine maximal torus is a real Cartan subalgebra.
Complexification preserves its self-normalizer and commutativity, so Mathlib's
crystallographic root system applies to this torus (not an abstract Cartan
with no comparison to the exponential). -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie LieAlgebra TensorProduct
open scoped Manifold ContDiff TensorProduct
namespace CartanDetection
namespace ToralCartan
section Algebra
variable {L : Type} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)

abbrev complexSub := (LieHom.baseChange ℂ H.incl).range

theorem mem_complexSub (z : ℂ ⊗[ℝ] L) : z ∈ complexSub H ↔ realPart L z ∈ H ∧ imaginaryPart L z ∈ H := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨a,b,rfl⟩ := exists_one_tmul_add_I_tmul u
    simp [LieHom.baseChange_tmul]
  · rintro ⟨ha,hb⟩
    refine ⟨1 ⊗ₜ[ℝ] (⟨_,ha⟩ : H) + Complex.I ⊗ₜ[ℝ] (⟨_,hb⟩ : H),?_⟩
    change (LieHom.baseChange ℂ H.incl) (_ + _) = z
    rw [map_add,LieHom.baseChange_tmul,LieHom.baseChange_tmul]
    exact one_tmul_realPart_add_I_tmul_imaginaryPart L z

instance [IsLieAbelian H] : IsLieAbelian (complexSub H) := by
  constructor
  rintro ⟨_,⟨u,rfl⟩⟩ ⟨_,⟨v,rfl⟩⟩
  apply Subtype.ext
  change ⁅LieHom.baseChange ℂ H.incl u,LieHom.baseChange ℂ H.incl v⁆ = 0
  rw [← LieHom.map_lie]
  obtain ⟨a,b,rfl⟩ := exists_one_tmul_add_I_tmul u
  obtain ⟨c,d,rfl⟩ := exists_one_tmul_add_I_tmul v
  have ht (p q : H) : ⁅(p : L),(q : L)⁆ = 0 := LieSubalgebra.lie_eq_zero_of_mem p.2 q.2 (H := H)
  simp [add_lie,lie_add,ht]

instance [H.IsCartanSubalgebra] [IsLieAbelian H] : (complexSub H).IsCartanSubalgebra := by
  refine ⟨inferInstance,le_antisymm ?_ (complexSub H).le_normalizer⟩
  intro z hz
  apply (mem_complexSub H z).mpr
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H)]
  apply And.intro <;> apply (H.mem_normalizer_iff _).mpr <;> intro x hx
  all_goals
    have hmem : (1 : ℂ) ⊗ₜ[ℝ] x ∈ complexSub H := ⟨1 ⊗ₜ[ℝ] (⟨x,hx⟩ : H),LieHom.baseChange_tmul ..⟩
    have he := (mem_complexSub H _).mp (((complexSub H).mem_normalizer_iff _).mp hz _ hmem)
    obtain ⟨a,b,rfl⟩ := exists_one_tmul_add_I_tmul z
    first | simpa [add_lie] using he.1 | simpa [add_lie] using he.2

end Algebra
variable (U : CompactLie) (T : Subgroup U.G) (hT : IsMaximalTorus T)
local notation "I₀" => model U.E
local notation "𝔲" => LeftInvariantDerivation I₀ U.G
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold
abbrev realTorus := lieSubalgebraOfSubgroup (I := I₀) T

include hT in
theorem torus_isCartan : (realTorus U T).IsCartanSubalgebra := by
  let := hT.isTorus.isMulCommutative
  let H := realTorus U T
  refine ⟨inferInstance,le_antisymm ?_ H.le_normalizer⟩
  obtain ⟨B,_,hpos,hAd⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I₀) (G := U.G)
  have hinv := lieInvariant_of_isInvariantForm hAd
  intro x hx
  apply hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero
  intro y hy
  have hxy := (H.mem_normalizer_iff x).mp hx y hy
  have hcomm := lie_eq_zero_of_mem_lieSubalgebraOfSubgroup (K := T) hy hxy
  have he := hinv y x ⁅x,y⁆
  rw [← lie_skew,map_neg,LinearMap.neg_apply,hcomm,map_zero,neg_zero,neg_eq_zero] at he
  by_contra hn; exact (hpos _ hn).ne' he

/-- The ordinary complex root pairing on the complexification of this maximal
torus. Real period normalization is separate from this algebraic construction. -/
def complexRoots [SimplyConnectedSpace U.G] :=
  letI :  FiniteDimensional ℝ 𝔲 := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  letI := hT.isTorus.isMulCommutative
  letI := torus_isCartan U T hT
  letI : IsKilling ℂ (ℂ ⊗[ℝ] 𝔲) := (isKilling_baseChange_iff ℝ ℂ 𝔲).mpr U.isKilling
  IsKilling.rootSystem (complexSub (realTorus U T))

end ToralCartan
end CartanDetection
