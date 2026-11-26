module
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
public import TauCeti.Geometry.Lie.Functor
public import Mathlib.Topology.Order.IntermediateValue

/-! The factor of two in Helgason VII.8.2. In real root coordinates normalized
by 2π, the first restricted walls have absolute value 1/2. Thus doubling a
point of a closed cell adjacent to zero gives root values of absolute value at
most one. Such a point in the coroot lattice is zero (the minuscule criterion).
This does not identify the exponential kernel with the coroot lattice. -/
@[expose] public section
noncomputable section
open Set Manifold TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection.Helgason

theorem closed_cell_bound {A : Type*} [TopologicalSpace A] [Zero A] {Q : Set A}
    (hQ : IsPreconnected Q) (h0 : (0 : A) ∈ closure Q) (f : C(A,ℝ)) (hf : f 0 = 0)
    {c : ℝ} (hc : 0 < c) (hwall : ∀ a ∈ Q, |f a| ≠ c) : ∀ a ∈ closure Q, |f a| ≤ c := by
  let U : Set A := {a | |f a| < c}
  have hu : IsOpen U := isOpen_lt f.continuous.abs continuous_const
  obtain ⟨a,ha,hqa⟩ := mem_closure_iff.mp h0 U hu (by simpa [U,hf] using hc)
  apply closure_minimal _ (isClosed_le f.continuous.abs continuous_const)
  intro b hb
  change |f b| ≤ c
  by_contra! h
  obtain ⟨z,hz,he⟩ := hQ.intermediate_value hqa hb f.continuous.abs.continuousOn
    (show c ∈ Icc |f a| |f b| from ⟨le_of_lt ha,le_of_lt h⟩)
  exact hwall z hz he

/-- A separating system of wall coordinates embeds the closed cell in a compact
box. This also covers a zero-dimensional radial space with no wall coordinates. -/
theorem compact_closed_cell {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (f : ι → Module.Dual ℝ A) (sep : ∀ x, (∀ i, f i x = 0) → x = 0)
    {Q : Set A} (hQ : IsPreconnected Q) (h0 : (0 : A) ∈ closure Q) {c : ℝ} (hc : 0 < c)
    (walls : ∀ i a, a ∈ Q → |f i a| ≠ c) : IsCompact (closure Q) := by
  let F := LinearMap.pi f
  have emb := LinearMap.isClosedEmbedding_of_injective (f := F) (LinearMap.ker_eq_bot'.mpr
    fun x hx => sep x (fun i => congrFun hx i))
  refine (emb.isCompact_preimage (isCompact_univ_pi (fun _ : ι => isCompact_Icc (a := -c) (b := c)))).of_isClosed_subset isClosed_closure ?_
  intro a ha i _
  exact abs_le.mp (closed_cell_bound hQ h0 ⟨f i,(f i).continuous_of_finiteDimensional⟩
    ((f i).map_zero) hc (walls i) a ha)

/-- Algebraic version of the closed-alcove endpoint test (VII.6.1): here the
lattice is explicitly the coroot span, not just any sublattice of coweights. -/
theorem zero_of_doubled_period {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (P : RootPairing ι ℝ M N) [P.IsCrystallographic] {Q : Set N}
    (hQ : IsPreconnected Q) (h0 : (0 : N) ∈ closure Q)
    (hwall : ∀ i a, a ∈ Q → |P.root' i a| ≠ 1/2) {a : N} (ha : a ∈ closure Q)
    (hΛ : (2 : ℝ) • a ∈ P.corootSpan ℤ) : a = 0 := by
  have h := P.eq_zero_of_mem_corootSpan_of_forall_abs_root'_lt_two hΛ fun i => by
    have hb := closed_cell_bound hQ h0 ⟨P.root' i,(P.root' i).continuous_of_finiteDimensional⟩
      ((P.root' i).map_zero) (by norm_num : (0 : ℝ) < 1/2) (hwall i) a ha
    change |P.root' i a| ≤ 1/2 at hb
    rw [map_smul, smul_eq_mul, abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

theorem exp_double_of_fixed {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [LieGroup J ∞ G]
    (σ : ContMDiffMonoidMorphism J J ∞ G G) (v : LeftInvariantDerivation J G)
    (hv : lieMap σ v = -v) (hk : σ (lieExp v) = lieExp v) : lieExp ((2 : ℝ) • v) = 1 := by
  have h : (lieExp v)⁻¹ = lieExp v := (lieExp_neg v).symm.trans
    ((congrArg lieExp hv.symm).trans ((map_lieExp σ v).symm.trans hk))
  rw [show (2 : ℝ) = 1+1 by norm_num,lieExp_add_smul,one_smul]
  exact (congrArg (· * lieExp v) h.symm).trans (inv_mul_cancel ..)

end CartanDetection.Helgason
