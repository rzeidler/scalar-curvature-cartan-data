module
public import CartanDetection.Lib.OddChernCalculus
public import CartanDetection.CharacterClasses

/-! Odd classes in the de Rham algebra anticommute and square to zero; odd characters and their
pullbacks are odd. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I M) in
/-- The span of the homogeneous classes of odd degree. -/
def oddClasses : Submodule ℝ (deRhamAlgebra I M) :=
  Submodule.span ℝ {x | ∃ (k : ℕ) (c : deRhamCohomology I M (2 * k + 1)),
    x = DirectSum.of (deRhamCohomology I M) (2 * k + 1) c}

theorem of_mem_oddClasses (k : ℕ) (c : deRhamCohomology I M (2 * k + 1)) :
    DirectSum.of (deRhamCohomology I M) (2 * k + 1) c ∈ oddClasses I M :=
  Submodule.subset_span ⟨k, c, rfl⟩

/-- Odd classes anticommute. -/
theorem odd_anticomm {a b : deRhamAlgebra I M} (ha : a ∈ oddClasses I M)
    (hb : b ∈ oddClasses I M) : a * b = -(b * a) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, c, rfl⟩ := hx
      obtain ⟨l, d, rfl⟩ := hy
      have hodd : Odd ((2 * k + 1) * (2 * l + 1)) := ⟨2 * k * l + k + l, by ring⟩
      rw [deRhamAlgebra.of_mul_of_comm, hodd.neg_one_pow, neg_smul, one_smul]
    | zero => rw [mul_zero, zero_mul, neg_zero]
    | add y z _ _ hy hz => rw [mul_add, add_mul, hy, hz, neg_add]
    | smul r y _ hy => rw [mul_smul_comm, smul_mul_assoc, hy, smul_neg]
  | zero => rw [mul_zero, zero_mul, neg_zero]
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy, neg_add]
  | smul r x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx, smul_neg]

/-- Odd classes square to zero. -/
theorem odd_sq {a : deRhamAlgebra I M} (ha : a ∈ oddClasses I M) : a * a = 0 := by
  have h := odd_anticomm ha ha
  have h2 : (2 : ℝ) • (a * a) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable [FiniteDimensional ℝ E]

theorem oddChernClass_mem (γ γi : EndMap I M V) : oddChernClass γ γi ∈ oddClasses I M := by
  rw [oddChernClass_eq γ γi _ le_rfl]
  exact Submodule.sum_mem _ fun k _ => of_mem_oddClasses k _

theorem oddCharacter_mem {H₀ : CompactLie} (ρ : UnitaryRep H₀) :
    oddCharacter ρ ∈ oddClasses (model H₀.E) H₀.G :=
  oddChernClass_mem _ _

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

omit [FiniteDimensional ℝ E] in
/-- Pullbacks of odd classes are odd. -/
theorem pullback_mem_oddClasses (f : M' → M) (hf : ContMDiff I' I ∞ f) {a : deRhamAlgebra I M}
    (ha : a ∈ oddClasses I M) : pullback f hf a ∈ oddClasses I' M' := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, c, rfl⟩ := hx
    rw [pullback, DirectSum.lmap_of]
    exact of_mem_oddClasses k _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

end CartanDetection
