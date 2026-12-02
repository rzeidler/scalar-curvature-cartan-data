module
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! The Casimir of a compact Lie algebra with a toral subalgebra equal to its own
centralizer, on a vector of extremal weight. Everything is expressed with an explicit
bracket on a real inner product space, so that no second module structure is needed. -/
@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace
namespace CartanDetection.ToralCasimir

section Joint
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- A commuting finite family of symmetric operators has a joint eigenvector in
every nonzero invariant subspace. -/
theorem exists_joint_eigenvector {n : Type*} [Finite n] (T : n → E →ₗ[𝕜] E)
    (hT : ∀ i, (T i).IsSymmetric) (hc : ∀ i j, T i ∘ₗ T j = T j ∘ₗ T i)
    (W : Submodule 𝕜 E) (hW : W ≠ ⊥) (hinv : ∀ i, ∀ w ∈ W, T i w ∈ W) :
    ∃ (γ : n → 𝕜) (w : E), w ∈ W ∧ w ≠ 0 ∧ ∀ i, T i w = γ i • w := by
  let S (i : n) : W →ₗ[𝕜] W := (T i).restrict (hinv i)
  have hS (i) : (S i).IsSymmetric := (hT i).restrict_invariant (hinv i)
  have hcomm : Pairwise (fun i j => Commute (S i) (S j)) := fun i j _ => by
    apply LinearMap.ext; intro w; apply Subtype.ext
    exact DFunLike.congr_fun (hc i j) w.val
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hS hcomm
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  by_contra hne
  push Not at hne
  have hbot : (⨆ γ : n → 𝕜, ⨅ j, Module.End.eigenspace (S j) (γ j)) = ⊥ := by
    apply iSup_eq_bot.mpr
    intro γ
    apply eq_bot_iff.mpr
    intro w hw
    by_contra hw0
    obtain ⟨i, hi⟩ := hne γ w.val w.prop (fun h => hw0 (Subtype.ext h))
    apply hi
    have := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hw i)
    exact congrArg Subtype.val this
  exact top_ne_bot (htop.symm.trans hbot)

end Joint

section Lie
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

/-- A compact Lie algebra `k` with a toral subalgebra `t` equal to its centralizer in `k`,
inside an ambient space with explicit bracket and invariant inner product. -/
structure ToralData (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (k t : Submodule ℝ L) : Prop where
  skew : ∀ x y, br x y = -br y x
  jacobi : ∀ x y z, br x (br y z) = br (br x y) z + br y (br x z)
  inv : ∀ x y z, ⟪br x y, z⟫_ℝ = ⟪x, br y z⟫_ℝ
  tk : t ≤ k
  closed : ∀ x ∈ k, ∀ y ∈ k, br x y ∈ k
  abelian : ∀ x ∈ t, ∀ y ∈ t, br x y = 0
  central : ∀ x ∈ k, (∀ u ∈ t, br u x = 0) → x ∈ t

/-- The ordered pair (x,y) rotates with speed α under the torus. -/
def Pair (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (t : Submodule ℝ L) (α : Module.Dual ℝ t) (x y : L) : Prop :=
  ∀ u : t, br u x = α u • y ∧ br u y = -(α u) • x

variable {br : L →ₗ[ℝ] L →ₗ[ℝ] L} {k t : Submodule ℝ L} (d : ToralData br k t)
include d

theorem ToralData.self (x : L) : br x x = 0 := by
  have h := d.skew x x
  have h2 : (2:ℝ) • br x x = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem ToralData.adSkew (y x z : L) : ⟪br y x, z⟫_ℝ = -⟪x, br y z⟫_ℝ := by
  rw [d.skew y x, inner_neg_left, d.inv]

omit d in
theorem Pair.swap {α : Module.Dual ℝ t} {x y : L} (h : Pair br t α x y) : Pair br t (-α) y x := by
  intro u
  obtain ⟨h1, h2⟩ := h u
  refine ⟨by simpa using h2, by simpa using h1⟩

omit d in
theorem Pair.smul {α : Module.Dual ℝ t} {x y : L} (h : Pair br t α x y) (c : ℝ) :
    Pair br t α (c • x) (c • y) := by
  intro u
  obtain ⟨h1, h2⟩ := h u
  refine ⟨by rw [map_smul, h1, smul_comm], by rw [map_smul, h2, smul_comm]⟩

theorem Pair.inner_br {α : Module.Dual ℝ t} {x y : L} (h : Pair br t α x y) (u : t) :
    ⟪(u : L), br x y⟫_ℝ = α u * ⟪y, y⟫_ℝ ∧ ⟪(u : L), br x y⟫_ℝ = α u * ⟪x, x⟫_ℝ := by
  obtain ⟨h1, h2⟩ := h u
  constructor
  · rw [← d.inv, h1, inner_smul_left]; rfl
  · have := d.inv u y x
    rw [h2, inner_smul_left, d.skew y x, inner_neg_right] at this
    simp only [conj_trivial] at this
    linarith

theorem Pair.norm_eq {α : Module.Dual ℝ t} (hα : α ≠ 0) {x y : L} (h : Pair br t α x y) :
    ⟪x, x⟫_ℝ = ⟪y, y⟫_ℝ := by
  obtain ⟨u, hu⟩ : ∃ u, α u ≠ 0 := by
    by_contra hn; push Not at hn; exact hα (LinearMap.ext hn)
  obtain ⟨a, b⟩ := h.inner_br d u
  exact mul_left_cancel₀ hu (b.symm.trans a)

theorem Pair.orth {α : Module.Dual ℝ t} (hα : α ≠ 0) {x y : L} (h : Pair br t α x y) :
    ⟪x, y⟫_ℝ = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, α u ≠ 0 := by
    by_contra hn; push Not at hn; exact hα (LinearMap.ext hn)
  have := d.inv u x x
  rw [(h u).1, d.self, inner_zero_right, inner_smul_left] at this
  simp only [conj_trivial] at this
  rw [real_inner_comm]
  exact (mul_eq_zero.mp this).resolve_left hu

theorem Pair.orth_torus {α : Module.Dual ℝ t} (hα : α ≠ 0) {x y : L} (h : Pair br t α x y)
    (v : L) (hv : v ∈ t) : ⟪x, v⟫_ℝ = 0 ∧ ⟪y, v⟫_ℝ = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, α u ≠ 0 := by
    by_contra hn; push Not at hn; exact hα (LinearMap.ext hn)
  have a := d.adSkew u y v
  rw [(h u).2, d.abelian u u.prop v hv, inner_zero_right, inner_smul_left] at a
  have b := d.adSkew u x v
  rw [(h u).1, d.abelian u u.prop v hv, inner_zero_right, inner_smul_left] at b
  simp only [conj_trivial, neg_zero, neg_mul, neg_eq_zero] at a b
  exact ⟨(mul_eq_zero.mp a).resolve_left hu, (mul_eq_zero.mp b).resolve_left hu⟩

theorem Pair.br_mem {α : Module.Dual ℝ t} {x y : L} (h : Pair br t α x y) (hx : x ∈ k) (hy : y ∈ k) :
    br x y ∈ t := by
  apply d.central _ (d.closed x hx y hy)
  intro u hu
  obtain ⟨h1, h2⟩ := h ⟨u, hu⟩
  change br u x = _ at h1; change br u y = _ at h2
  rw [d.jacobi, h1, h2]
  simp [d.self]

/-- Root planes have multiplicity one: two orthonormal rotation pairs of the same nonzero
speed cannot be orthogonal to each other. -/
theorem Pair.unique_plane {α : Module.Dual ℝ t} (hα : α ≠ 0) {x y x' y' : L}
    (h : Pair br t α x y) (h' : Pair br t α x' y')
    (hx : x ∈ k) (hy : y ∈ k) (hx' : x' ∈ k) (hy' : y' ∈ k)
    (n1 : ⟪x, x⟫_ℝ = 1) (n2 : ⟪x', x'⟫_ℝ = 1)
    (o1 : ⟪x, x'⟫_ℝ = 0) (o2 : ⟪x, y'⟫_ℝ = 0) (o3 : ⟪y, x'⟫_ℝ = 0) (o4 : ⟪y, y'⟫_ℝ = 0) : False := by
  let H : t := ⟨br x y, h.br_mem d hx hy⟩
  have hH (u : t) : ⟪(u : L), br x y⟫_ℝ = α u := by rw [(h.inner_br d u).2, n1, mul_one]
  have hHH : ⟪br x y, br x y⟫_ℝ = α H := hH H
  have hpos : 0 < α H := by
    rw [← hHH]
    apply real_inner_self_pos.mpr
    intro h0
    obtain ⟨u, hu⟩ : ∃ u, α u ≠ 0 := by
      by_contra hn; push Not at hn; exact hα (LinearMap.ext hn)
    apply hu
    rw [← hH u, h0, inner_zero_right]
  -- The two brackets pairing the planes vanish.
  have zero_of (a : L) (ha : a ∈ k) (hc : ∀ u : t, br u a = 0)
      (ho : ∀ A : t, ⟪a, (A : L)⟫_ℝ = 0) : a = 0 := by
    have hat : a ∈ t := d.central a ha fun u hu => hc ⟨u, hu⟩
    exact inner_self_eq_zero.mp (ho ⟨a, hat⟩)
  have ha : br x x' + br y y' = 0 := by
    apply zero_of _ (k.add_mem (d.closed x hx x' hx') (d.closed y hy y' hy'))
    · intro u
      rw [map_add, d.jacobi u x x', d.jacobi u y y', (h u).1, (h u).2, (h' u).1, (h' u).2]
      simp only [map_smul, LinearMap.smul_apply]
      module
    · intro A
      have e1 : br x' A = -(α A • y') := by rw [d.skew, (h' A).1]
      have e2 : br y' A = α A • x' := by rw [d.skew, (h' A).2]; simp
      rw [inner_add_left, d.inv, d.inv, e1, e2, inner_neg_right, inner_smul_right,
        inner_smul_right, o2, o3]
      simp
  have hb : br x y' - br y x' = 0 := by
    apply zero_of _ (k.sub_mem (d.closed x hx y' hy') (d.closed y hy x' hx'))
    · intro u
      rw [map_sub, d.jacobi u x y', d.jacobi u y x', (h u).1, (h u).2, (h' u).1, (h' u).2]
      simp only [map_smul, LinearMap.smul_apply]
      module
    · intro A
      have e1 : br x' A = -(α A • y') := by rw [d.skew, (h' A).1]
      have e2 : br y' A = α A • x' := by rw [d.skew, (h' A).2]; simp
      rw [inner_sub_left, d.inv, d.inv, e1, e2, inner_neg_right, inner_smul_right,
        inner_smul_right, o1, o4]
      simp
  have ha' : br x x' = -br y y' := eq_neg_of_add_eq_zero_left ha
  have hb' : br x y' = br y x' := sub_eq_zero.mp hb
  have hN : 0 ≤ ⟪br x x', br x x'⟫_ℝ := real_inner_self_nonneg
  have hM : 0 ≤ ⟪br y x', br y x'⟫_ℝ := real_inner_self_nonneg
  have key : ⟪br x x', br y y'⟫_ℝ = α H + ⟪br y x', br y x'⟫_ℝ := by
    rw [d.adSkew x x' (br y y'), d.jacobi x y y', hb', inner_add_right]
    have e3 : br (br x y) y' = -(α H) • x' := (h' H).2
    rw [e3, inner_smul_right, n2, d.adSkew y x' (br y x')]
    ring
  have : ⟪br x x', br x x'⟫_ℝ = -(α H + ⟪br y x', br y x'⟫_ℝ) := by
    nth_rewrite 2 [ha']
    rw [inner_neg_right, key]
  linarith

theorem ToralData.comm_ad {u v : L} (hu : u ∈ t) (hv : v ∈ t) (z : L) :
    br u (br v z) = br v (br u z) := by
  rw [d.jacobi, d.abelian u hu v hv]; simp

/-- Every nonzero torus-invariant subspace of `k` meeting the torus trivially contains
a rotation pair of nonzero speed. -/
theorem exists_pair (W : Submodule ℝ L) (hW : W ≠ ⊥) (hWk : W ≤ k)
    (hinv : ∀ u ∈ t, ∀ w ∈ W, br u w ∈ W) (hdisj : ∀ w ∈ W, w ∈ t → w = 0) :
    ∃ (α : Module.Dual ℝ t) (x y : L), α ≠ 0 ∧ x ∈ W ∧ y ∈ W ∧ x ≠ 0 ∧ Pair br t α x y := by
  let bt := Module.finBasis ℝ t
  let A (j : Fin (Module.finrank ℝ t)) : L →ₗ[ℝ] L := br (bt j)
  have Askew (j) (x y : L) : ⟪A j x, y⟫_ℝ = -⟪x, A j y⟫_ℝ := d.adSkew _ x y
  have Acomm (i j) (z : L) : A i (A j z) = A j (A i z) := d.comm_ad (bt i).prop (bt j).prop z
  have AW (j) (w : L) (hw : w ∈ W) : A j w ∈ W := hinv _ (bt j).prop w hw
  have prodSymm (i j) : (A i ∘ₗ A j).IsSymmetric := by
    intro x y
    change ⟪A i (A j x), y⟫_ℝ = ⟪x, A i (A j y)⟫_ℝ
    rw [Askew, Askew, neg_neg, Acomm]
  have prodComm (i j i' j') : (A i ∘ₗ A j) ∘ₗ (A i' ∘ₗ A j') = (A i' ∘ₗ A j') ∘ₗ (A i ∘ₗ A j) := by
    apply LinearMap.ext; intro z
    change A i (A j (A i' (A j' z))) = A i' (A j' (A i (A j z)))
    rw [Acomm j i', Acomm i i', Acomm j j', Acomm i j']
  -- First round: joint eigenvector of the squares.
  obtain ⟨γ, w, hwW, hw0, hγ⟩ := exists_joint_eigenvector (fun j => A j ∘ₗ A j)
    (fun j => prodSymm j j) (fun i j => prodComm i i j j) W hW (fun j w hw => AW j _ (AW j w hw))
  have hγ' (j) : A j (A j w) = γ j • w := hγ j
  let W₁ : Submodule ℝ L := W ⊓ ⨅ j, LinearMap.ker ((A j ∘ₗ A j) - γ j • LinearMap.id)
  have memW₁ (z : L) : z ∈ W₁ ↔ z ∈ W ∧ ∀ j, A j (A j z) = γ j • z := by
    simp only [W₁, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, LinearMap.comp_apply]
  have hwW₁ : w ∈ W₁ := (memW₁ w).mpr ⟨hwW, hγ'⟩
  have W₁inv (i) (z : L) (hz : z ∈ W₁) : A i z ∈ W₁ := by
    obtain ⟨h1, h2⟩ := (memW₁ z).mp hz
    refine (memW₁ _).mpr ⟨AW i z h1, fun j => ?_⟩
    rw [Acomm j i, Acomm j i, h2, map_smul]
  have sq (j) (z : L) : ⟪A j z, A j z⟫_ℝ = -⟪z, A j (A j z)⟫_ℝ := Askew j z _
  obtain ⟨j₀, hj₀⟩ : ∃ j, γ j ≠ 0 := by
    by_contra hn; push Not at hn
    apply hw0
    apply hdisj w hwW
    apply d.central w (hWk hwW)
    intro u hu
    have hz (j) : A j w = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [sq, hγ', hn, zero_smul, inner_zero_right, neg_zero]
    have hl : (br.flip w) ∘ₗ t.subtype = 0 := bt.ext fun j => hz j
    exact DFunLike.congr_fun hl ⟨u, hu⟩
  have hneg : γ j₀ < 0 := by
    have h1 := sq j₀ w
    rw [hγ', inner_smul_right] at h1
    have h2 : 0 < ⟪w, w⟫_ℝ := real_inner_self_pos.mpr hw0
    have h3 : 0 ≤ ⟪A j₀ w, A j₀ w⟫_ℝ := real_inner_self_nonneg
    rcases lt_or_gt_of_ne hj₀ with h | h
    · exact h
    · nlinarith
  let c := Real.sqrt (-γ j₀)
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hcc : c * c = -γ j₀ := Real.mul_self_sqrt (by linarith)
  -- Second round: joint eigenvector of the products with the chosen direction.
  obtain ⟨δ, x, hxW₁, hx0, hδ⟩ := exists_joint_eigenvector (fun j => A j ∘ₗ A j₀)
    (fun j => prodSymm j j₀) (fun i j => prodComm i j₀ j j₀) W₁ (fun h => hw0 (by
      have := h ▸ hwW₁; exact this))
    (fun j z hz => W₁inv j _ (W₁inv j₀ z hz))
  have hδ' (j) : A j (A j₀ x) = δ j • x := hδ j
  have hxx : A j₀ (A j₀ x) = γ j₀ • x := ((memW₁ x).mp hxW₁).2 j₀
  let y := c⁻¹ • A j₀ x
  let a (j : Fin (Module.finrank ℝ t)) : ℝ := -(δ j) / c
  let α : Module.Dual ℝ t := bt.constr ℝ a
  have hα (j) : α (bt j) = a j := bt.constr_basis ℝ a j
  have e1 (j) : A j x = a j • y := by
    have hx' : x = (-(c * c)⁻¹) • A j₀ (A j₀ x) := by
      have h1 : (-(c * c)⁻¹ * γ j₀) = 1 := by rw [hcc]; field_simp
      rw [hxx, smul_smul, h1, one_smul]
    calc A j x = (-(c * c)⁻¹) • A j (A j₀ (A j₀ x)) := by nth_rewrite 1 [hx']; rw [map_smul]
      _ = (-(c * c)⁻¹) • A j₀ (δ j • x) := by rw [Acomm j j₀, hδ']
      _ = a j • y := by
        simp only [map_smul, y, a, smul_smul]
        congr 1
        field_simp
  have e2 (j) : A j y = -(a j) • x := by
    simp only [y, a, map_smul, hδ', smul_smul]
    congr 1
    field_simp
  refine ⟨α, x, y, ?_, ((memW₁ x).mp hxW₁).1, W.smul_mem _ ((memW₁ _).mp (W₁inv j₀ x hxW₁)).1, hx0, ?_⟩
  · intro h0
    have h1 : a j₀ = 0 := by rw [← hα, h0]; rfl
    have h2 : δ j₀ = γ j₀ := by
      have := (hδ' j₀).symm.trans hxx
      exact smul_left_injective ℝ hx0 this
    simp only [a, h2] at h1
    have : γ j₀ = 0 := by
      have := div_eq_zero_iff.mp h1
      rcases this with h | h
      · linarith
      · exact absurd h hc.ne'
    exact hj₀ this
  · intro u
    have l1 : (br.flip x) ∘ₗ t.subtype = α.smulRight y := bt.ext fun j => by
      change A j x = α (bt j) • y
      rw [hα, e1]
    have l2 : (br.flip y) ∘ₗ t.subtype = (-α).smulRight x := bt.ext fun j => by
      change A j y = (-α) (bt j) • x
      rw [LinearMap.neg_apply, hα, e2]
    exact ⟨DFunLike.congr_fun l1 u, DFunLike.congr_fun l2 u⟩

theorem Pair.ne_zero_right {α : Module.Dual ℝ t} (hα : α ≠ 0) {x y : L} (h : Pair br t α x y)
    (hx : x ≠ 0) : y ≠ 0 := by
  intro hy
  have := h.norm_eq d hα
  rw [hy, inner_zero_left] at this
  exact hx (inner_self_eq_zero.mp this)

/-- Root planes of distinct positive roots are orthogonal. -/
theorem Pair.orth_of_ne {α β : Module.Dual ℝ t} (u₀ : t) (ha : 0 < α u₀) (hb : 0 < β u₀)
    (hne : α ≠ β) {x y x' y' : L} (h : Pair br t α x y) (h' : Pair br t β x' y') :
    ⟪x, x'⟫_ℝ = 0 ∧ ⟪x, y'⟫_ℝ = 0 ∧ ⟪y, x'⟫_ℝ = 0 ∧ ⟪y, y'⟫_ℝ = 0 := by
  have eqs (u : t) : α u * ⟪y, x'⟫_ℝ = -(β u * ⟪x, y'⟫_ℝ) ∧ α u * ⟪y, y'⟫_ℝ = β u * ⟪x, x'⟫_ℝ ∧
      α u * ⟪x, x'⟫_ℝ = β u * ⟪y, y'⟫_ℝ ∧ α u * ⟪x, y'⟫_ℝ = -(β u * ⟪y, x'⟫_ℝ) := by
    have a1 := d.adSkew u x x'
    have a2 := d.adSkew u x y'
    have a3 := d.adSkew u y x'
    have a4 := d.adSkew u y y'
    rw [(h u).1, (h' u).1, inner_smul_left, inner_smul_right] at a1
    rw [(h u).1, (h' u).2, inner_smul_left, inner_smul_right] at a2
    rw [(h u).2, (h' u).1, inner_smul_left, inner_smul_right] at a3
    rw [(h u).2, (h' u).2, inner_smul_left, inner_smul_right] at a4
    simp only [conj_trivial] at a1 a2 a3 a4
    refine ⟨a1, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨u₁, hu₁⟩ : ∃ u, α u ≠ β u := by
    by_contra hn; push Not at hn; exact hne (LinearMap.ext hn)
  obtain ⟨p1, p2, p3, p4⟩ := eqs u₀
  obtain ⟨q1, q2, q3, q4⟩ := eqs u₁
  by_cases he : α u₀ = β u₀
  · rw [← he] at p1 p2 p3 p4
    have e1 : ⟪y, y'⟫_ℝ = ⟪x, x'⟫_ℝ := mul_left_cancel₀ ha.ne' p2
    have e2 : ⟪y, x'⟫_ℝ = -⟪x, y'⟫_ℝ := by
      apply mul_left_cancel₀ ha.ne'; rw [p1]; ring
    rw [e1] at q2
    rw [e2] at q1
    have z1 : ⟪x, x'⟫_ℝ = 0 := by
      have : (α u₁ - β u₁) * ⟪x, x'⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hu₁)
    have z2 : ⟪x, y'⟫_ℝ = 0 := by
      have : (α u₁ - β u₁) * ⟪x, y'⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hu₁)
    exact ⟨z1, z2, by rw [e2, z2, neg_zero], by rw [e1, z1]⟩
  · have hs : α u₀ ^ 2 - β u₀ ^ 2 ≠ 0 := by
      have : α u₀ ^ 2 - β u₀ ^ 2 = (α u₀ - β u₀) * (α u₀ + β u₀) := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.mpr he) (by linarith : α u₀ + β u₀ ≠ 0)
    have z1 : ⟪x, x'⟫_ℝ = 0 := by
      have : (α u₀ ^ 2 - β u₀ ^ 2) * ⟪x, x'⟫_ℝ = 0 := by
        linear_combination α u₀ * p3 + β u₀ * p2
      exact (mul_eq_zero.mp this).resolve_left hs
    have z4 : ⟪y, y'⟫_ℝ = 0 := by
      rw [z1, mul_zero] at p2
      exact (mul_eq_zero.mp p2).resolve_left ha.ne'
    have z2 : ⟪x, y'⟫_ℝ = 0 := by
      have : (α u₀ ^ 2 - β u₀ ^ 2) * ⟪x, y'⟫_ℝ = 0 := by
        linear_combination α u₀ * p4 - β u₀ * p1
      exact (mul_eq_zero.mp this).resolve_left hs
    have z3 : ⟪y, x'⟫_ℝ = 0 := by
      rw [z2, mul_zero, neg_zero] at p1
      exact (mul_eq_zero.mp p1).resolve_left ha.ne'
    exact ⟨z1, z2, z3, z4⟩

/-- Nonzero rotation speeds realized in `k`. -/
def roots (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (k t : Submodule ℝ L) : Set (Module.Dual ℝ t) :=
  {α | α ≠ 0 ∧ ∃ x ∈ k, ∃ y ∈ k, x ≠ 0 ∧ Pair br t α x y}

theorem exists_unit_pair {α : Module.Dual ℝ t} (hα : α ∈ roots br k t) :
    ∃ x y : L, x ∈ k ∧ y ∈ k ∧ Pair br t α x y ∧ ⟪x, x⟫_ℝ = 1 := by
  obtain ⟨_, x, hx, y, hy, hx0, h⟩ := hα
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  refine ⟨‖x‖⁻¹ • x, ‖x‖⁻¹ • y, k.smul_mem _ hx, k.smul_mem _ hy, h.smul _, ?_⟩
  rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  field_simp

/-- An orthonormal basis of `k` adapted to the torus and the planes of the positive roots. -/
theorem exists_adapted_basis (u₀ : t) (hreg : ∀ α ∈ roots br k t, α u₀ ≠ 0)
    (Φ : Finset (Module.Dual ℝ t)) (hΦ : ∀ α, α ∈ Φ ↔ α ∈ roots br k t ∧ 0 < α u₀) :
    ∃ (bt : OrthonormalBasis (Fin (Module.finrank ℝ t)) ℝ t) (x y : Φ → L)
      (b : OrthonormalBasis (Fin (Module.finrank ℝ t) ⊕ (Φ × Bool)) ℝ k),
      (∀ α, x α ∈ k ∧ y α ∈ k ∧ Pair br t α.val (x α) (y α) ∧ ⟪x α, x α⟫_ℝ = 1) ∧
      (∀ j, (b (.inl j) : L) = bt j) ∧
      ∀ α, (b (.inr (α, false)) : L) = x α ∧ (b (.inr (α, true)) : L) = y α := by
  classical
  let bt := stdOrthonormalBasis ℝ t
  have hr (α : Φ) := (hΦ α.val).mp α.prop
  choose x y hx hy hp hn using fun α : Φ => exists_unit_pair d (hr α).1
  have hα0 (α : Φ) : α.val ≠ 0 := (hr α).1.1
  have hny (α : Φ) : ⟪y α, y α⟫_ℝ = 1 := ((hp α).norm_eq d (hα0 α)).symm.trans (hn α)
  have hxy (α : Φ) : ⟪x α, y α⟫_ℝ = 0 := (hp α).orth d (hα0 α)
  have hT (j) (α : Φ) : ⟪(bt j : L), x α⟫_ℝ = 0 ∧ ⟪(bt j : L), y α⟫_ℝ = 0 := by
    obtain ⟨a, b⟩ := (hp α).orth_torus d (hα0 α) (bt j) (bt j).prop
    exact ⟨(real_inner_comm _ _).trans a, (real_inner_comm _ _).trans b⟩
  have hD (α β : Φ) (hne : α ≠ β) := (hp α).orth_of_ne d u₀ (hr α).2 (hr β).2
    (fun h => hne (Subtype.ext h)) (hp β)
  have hbt (i j) : ⟪(bt i : L), (bt j : L)⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp bt.orthonormal i j
  let g : Fin (Module.finrank ℝ t) ⊕ (Φ × Bool) → L := fun i => match i with
    | .inl j => (bt j : L)
    | .inr (α, false) => x α
    | .inr (α, true) => y α
  have gk (i) : g i ∈ k := by
    rcases i with j | ⟨α, _ | _⟩
    · exact d.tk (bt j).prop
    · exact hx α
    · exact hy α
  have gon (i j) : ⟪g i, g j⟫_ℝ = if i = j then 1 else 0 := by
    rcases i with i | ⟨α, _ | _⟩ <;> rcases j with j | ⟨β, _ | _⟩
    · simpa [g] using hbt i j
    · simpa [g] using (hT i β).1
    · simpa [g] using (hT i β).2
    · simpa [g, real_inner_comm] using (hT j α).1
    · by_cases h : α = β
      · subst h; simpa [g] using hn α
      · simpa [g, h] using (hD α β h).1
    · by_cases h : α = β
      · subst h; simpa [g] using hxy α
      · simpa [g, h] using (hD α β h).2.1
    · simpa [g, real_inner_comm] using (hT j α).2
    · by_cases h : α = β
      · subst h; simpa [g, real_inner_comm] using hxy α
      · simpa [g, h] using (hD α β h).2.2.1
    · by_cases h : α = β
      · subst h; simpa [g] using hny α
      · simpa [g, h] using (hD α β h).2.2.2
  let F : Submodule ℝ L := Submodule.span ℝ (Set.range g)
  have gF (i) : g i ∈ F := Submodule.subset_span ⟨i, rfl⟩
  have Fk : F ≤ k := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact gk i)
  have tF : t ≤ F := by
    intro z hz
    have := congrArg Subtype.val (bt.sum_repr ⟨z, hz⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    rw [← this]
    exact F.sum_mem fun j _ => F.smul_mem _ (gF (.inl j))
  have Finv (u : L) (hu : u ∈ t) (f : L) (hf : f ∈ F) : br u f ∈ F := by
    have : F.map (br u) ≤ F := by
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rcases i with j | ⟨α, _ | _⟩
      · change br u (bt j) ∈ F
        rw [d.abelian u hu _ (bt j).prop]; exact F.zero_mem
      · change br u (x α) ∈ F
        have := ((hp α) ⟨u, hu⟩).1
        change br u (x α) = _ at this
        rw [this]; exact F.smul_mem _ (gF (.inr (α, true)))
      · change br u (y α) ∈ F
        have := ((hp α) ⟨u, hu⟩).2
        change br u (y α) = _ at this
        rw [this]; exact F.smul_mem _ (gF (.inr (α, false)))
    exact this ⟨f, hf, rfl⟩
  have kF : k ≤ F := by
    by_contra hkF
    let W : Submodule ℝ L := k ⊓ Fᗮ
    have hW : W ≠ ⊥ := by
      intro hb
      apply hkF
      intro z hz
      have h1 : z - F.starProjection z ∈ W :=
        ⟨k.sub_mem hz (Fk (Submodule.starProjection_apply_mem F z)),
          Submodule.sub_starProjection_mem_orthogonal z⟩
      rw [hb] at h1
      rw [sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp h1)]
      exact Submodule.starProjection_apply_mem F z
    have Winv : ∀ u ∈ t, ∀ w ∈ W, br u w ∈ W := by
      intro u hu w hw
      refine ⟨d.closed u (d.tk hu) w hw.1, ?_⟩
      intro f hf
      have := d.adSkew u f w
      rw [(Submodule.mem_orthogonal F w).mp hw.2 _ (Finv u hu f hf)] at this
      linarith
    have Wdisj : ∀ w ∈ W, w ∈ t → w = 0 := fun w hw hwt =>
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal F w).mp hw.2 w (tF hwt))
    obtain ⟨β, x', y', hβ, hx', hy', hx'0, hpair⟩ := exists_pair d W hW inf_le_left Winv Wdisj
    -- reduce to a positive root
    have main : ∀ (β : Module.Dual ℝ t) (x' y' : L), β ≠ 0 → x' ∈ W → y' ∈ W → x' ≠ 0 →
        Pair br t β x' y' → 0 < β u₀ → False := by
      intro β x' y' hβ hx' hy' hx'0 hpair hpos
      have hroot : β ∈ roots br k t := ⟨hβ, x', hx'.1, y', hy'.1, hx'0, hpair⟩
      let α : Φ := ⟨β, (hΦ β).mpr ⟨hroot, hpos⟩⟩
      have hc : ‖x'‖ ≠ 0 := norm_ne_zero_iff.mpr hx'0
      have orthF (w : L) (hw : w ∈ W) (f : L) (hf : f ∈ F) (c : ℝ) : ⟪f, c • w⟫_ℝ = 0 := by
        rw [inner_smul_right, (Submodule.mem_orthogonal F w).mp hw.2 f hf, mul_zero]
      refine (hp α).unique_plane d hβ (hpair.smul ‖x'‖⁻¹) (hx α) (hy α)
        (k.smul_mem _ hx'.1) (k.smul_mem _ hy'.1) (hn α) ?_
        (orthF x' hx' _ (gF (.inr (α, false))) _) (orthF y' hy' _ (gF (.inr (α, false))) _)
        (orthF x' hx' _ (gF (.inr (α, true))) _) (orthF y' hy' _ (gF (.inr (α, true))) _)
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      field_simp
    have hroot : β ∈ roots br k t := ⟨hβ, x', hx'.1, y', hy'.1, hx'0, hpair⟩
    rcases lt_or_gt_of_ne (hreg β hroot) with hlt | hgt
    · exact main (-β) y' x' (neg_ne_zero.mpr hβ) hy' hx' (hpair.ne_zero_right d hβ hx'0) hpair.swap
        (by simpa using hlt)
    · exact main β x' y' hβ hx' hy' hx'0 hpair hgt
  let f : Fin (Module.finrank ℝ t) ⊕ (Φ × Bool) → k := fun i => ⟨g i, gk i⟩
  have hon : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j => gon i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro z _
    have hz : (z : L) ∈ (Submodule.span ℝ (Set.range f)).map k.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact kF z.prop
    obtain ⟨z', hz', e⟩ := hz
    rwa [Subtype.ext e] at hz'
  refine ⟨bt, x, y, OrthonormalBasis.mk hon hsp, fun α => ⟨hx α, hy α, hp α, hn α⟩, ?_, ?_⟩
  · intro j; rw [OrthonormalBasis.coe_mk]
  · intro α; rw [OrthonormalBasis.coe_mk]; exact ⟨rfl, rfl⟩

end Lie

section Trace
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup M] [Module ℝ M]

/-- The contraction of a bilinear map does not depend on the orthonormal basis. -/
theorem sum_bilin_orthonormal {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : OrthonormalBasis ι ℝ E) (b' : OrthonormalBasis ι' ℝ E) (β : E →ₗ[ℝ] E →ₗ[ℝ] M) :
    ∑ i, β (b i) (b i) = ∑ j, β (b' j) (b' j) := by
  classical
  have h1 (i) : β (b i) (b i) = ∑ j, ∑ l, (⟪b' j, b i⟫_ℝ * ⟪b i, b' l⟫_ℝ) • β (b' j) (b' l) := by
    have e : β (b i) (b i) = β (∑ j, ⟪b' j, b i⟫_ℝ • b' j) (∑ l, ⟪b' l, b i⟫_ℝ • b' l) := by
      rw [b'.sum_repr']
    rw [e]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_comm (b i) (b' l), mul_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, b.sum_inner_mul_inner, orthonormal_iff_ite.mp b'.orthonormal]
  simp

end Trace

section Rayleigh
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- A symmetric operator all of whose eigenvalues are nonnegative is positive. -/
theorem nonneg_of_eigenvalues {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric)
    (h : ∀ (a : ℝ) (v : V), v ≠ 0 → T v = (a : ℂ) • v → 0 ≤ a) (x : V) :
    0 ≤ RCLike.re ⟪T x, x⟫_ℂ := by
  by_cases hx : x = 0
  · simp [hx]
  have : Nontrivial V := ⟨x, 0, hx⟩
  let q (y : {y : V // y ≠ 0}) : ℝ := RCLike.re ⟪T y, y⟫_ℂ / ‖(y : V)‖ ^ 2
  have hev := hT.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  have hm : 0 ≤ ⨅ y, q y := h _ v hv.2 (Module.End.mem_eigenspace_iff.mp hv.1)
  let T' := LinearMap.toContinuousLinearMap T
  have hbdd : BddBelow (Set.range q) := by
    refine ⟨-‖T'‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy : 0 < ‖(y : V)‖ ^ 2 := by have := norm_pos_iff.mpr y.prop; positivity
    have h1 : |RCLike.re ⟪T y, y⟫_ℂ| ≤ ‖T'‖ * ‖(y : V)‖ ^ 2 := by
      calc |RCLike.re ⟪T y, y⟫_ℂ| ≤ ‖⟪T y, y⟫_ℂ‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖T' y‖ * ‖(y : V)‖ := norm_inner_le_norm _ _
        _ ≤ ‖T'‖ * ‖(y : V)‖ * ‖(y : V)‖ := by gcongr; exact T'.le_opNorm _
        _ = _ := by ring
    change -‖T'‖ ≤ RCLike.re ⟪T y, y⟫_ℂ / ‖(y : V)‖ ^ 2
    rw [le_div_iff₀ hy]
    have := (abs_le.mp h1).1
    linarith
  have hq : (⨅ y, q y) ≤ q ⟨x, hx⟩ := ciInf_le hbdd _
  have hxx : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.mpr hx; positivity
  have : 0 ≤ q ⟨x, hx⟩ := hm.trans hq
  exact (div_nonneg_iff.mp this).elim (fun a => a.1) (fun a => absurd a.2 (not_le.mpr hxx))

end Rayleigh

section Rep
variable {L V : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {br : L →ₗ[ℝ] L →ₗ[ℝ] L} {k t : Submodule ℝ L}
  (R : L →ₗ[ℝ] (V →L[ℂ] V))

/-- Negative sum of squares over an orthonormal basis of `k`. -/
def casimir {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ k) : V →L[ℂ] V :=
  -∑ i, R (b i) * R (b i)

theorem casimir_eq {ι ι' : Type*} [Fintype ι] [Fintype ι'] (b : OrthonormalBasis ι ℝ k)
    (b' : OrthonormalBasis ι' ℝ k) : casimir R b = casimir R b' := by
  let β : k →ₗ[ℝ] k →ₗ[ℝ] (V →L[ℂ] V) := LinearMap.mk₂ ℝ (fun x y => R x * R y)
    (fun x y z => by simp [add_mul]) (fun c x y => by simp)
    (fun x y z => by simp [mul_add]) (fun c x y => by simp)
  exact congrArg Neg.neg (sum_bilin_orthonormal b b' β)

variable (d : ToralData br k t)
  (hR : ∀ x ∈ k, ∀ y ∈ k, R (br x y) = R x * R y - R y * R x)
  (hsk : ∀ x ∈ k, ∀ v w : V, ⟪R x v, w⟫_ℂ = -⟪v, R x w⟫_ℂ)
include d hR

theorem casimir_comm {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ k) (x : L) (hx : x ∈ k) :
    R x * casimir R b = casimir R b * R x := by
  classical
  let z (i : ι) : k := ⟨br x (b i), d.closed x hx _ (b i).prop⟩
  let c (i j : ι) : ℝ := ⟪(b j : L), br x (b i)⟫_ℝ
  have hc (i j) : c i j = -c j i := by
    change ⟪(b j : L), br x (b i)⟫_ℝ = -⟪(b i : L), br x (b j)⟫_ℝ
    rw [← d.adSkew x, real_inner_comm]
  have hz (i) : R (br x (b i)) = ∑ j, c i j • R (b j) := by
    have := congrArg (fun w : k => R (w : L)) (b.sum_repr' (z i))
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at this
    exact this.symm
  have term (i) : R x * (R (b i) * R (b i)) - (R (b i) * R (b i)) * R x =
      R (br x (b i)) * R (b i) + R (b i) * R (br x (b i)) := by
    rw [hR x hx _ (b i).prop]
    noncomm_ring
  have hsum : ∑ i, (R x * (R (b i) * R (b i)) - (R (b i) * R (b i)) * R x) = 0 := by
    simp_rw [term, hz, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    have e2 : ∑ i, ∑ j, R (b i) * c i j • R (b j) = ∑ i, ∑ j, -(c i j • R (b j) * R (b i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hc j i]
      simp
    rw [e2, ← Finset.sum_add_distrib]
    simp
  unfold casimir
  rw [mul_neg, neg_mul, neg_inj, Finset.mul_sum, Finset.sum_mul]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  exact hsum

omit d hR in
include hsk in
theorem casimir_symm {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ k) (v w : V) :
    ⟪casimir R b v, w⟫_ℂ = ⟪v, casimir R b w⟫_ℂ := by
  unfold casimir
  simp only [neg_apply, sum_apply, inner_neg_left, inner_neg_right, sum_inner, inner_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  change ⟪R (b i) (R (b i) v), w⟫_ℂ = ⟪v, R (b i) (R (b i) w)⟫_ℂ
  rw [hsk _ (b i).prop, hsk _ (b i).prop, neg_neg]

include hsk

theorem torus_comm (u u' : L) (hu : u ∈ t) (hu' : u' ∈ t) (v : V) : R u (R u' v) = R u' (R u v) := by
  have := hR u (d.tk hu) u' (d.tk hu')
  rw [d.abelian u hu u' hu', map_zero] at this
  exact DFunLike.congr_fun (sub_eq_zero.mp this.symm) v

/-- Every nonzero torus-invariant complex subspace contains a weight vector. -/
theorem exists_weight (E' : Submodule ℂ V) (hE : E' ≠ ⊥) (hinv : ∀ u ∈ t, ∀ v ∈ E', R u v ∈ E') :
    ∃ (μ : Module.Dual ℝ t) (v : V), v ∈ E' ∧ v ≠ 0 ∧
      ∀ u : t, R u v = (Complex.I * (μ u : ℂ)) • v := by
  let bt := Module.finBasis ℝ t
  let T (j : Fin (Module.finrank ℝ t)) : V →ₗ[ℂ] V := (-Complex.I) • (R (bt j) : V →ₗ[ℂ] V)
  have hTs (j) : (T j).IsSymmetric := by
    intro v w
    change ⟪(-Complex.I) • R (bt j) v, w⟫_ℂ = ⟪v, (-Complex.I) • R (bt j) w⟫_ℂ
    rw [inner_smul_left, inner_smul_right, hsk _ (d.tk (bt j).prop)]
    simp
  have hTc (i j) : T i ∘ₗ T j = T j ∘ₗ T i := by
    apply LinearMap.ext; intro v
    change (-Complex.I) • R (bt i) ((-Complex.I) • R (bt j) v) =
      (-Complex.I) • R (bt j) ((-Complex.I) • R (bt i) v)
    rw [map_smul, map_smul, torus_comm R d hR hsk _ _ (bt i).prop (bt j).prop v]
  obtain ⟨γ, v, hv, hv0, hγ⟩ := exists_joint_eigenvector T hTs hTc E' hE
    (fun j w hw => E'.smul_mem _ (hinv _ (bt j).prop w hw))
  have hγ' (j) : (-Complex.I) • R (bt j) v = γ j • v := hγ j
  have hreal (j) : ((γ j).re : ℂ) = γ j := by
    have h1 := hTs j v v
    change ⟪(-Complex.I) • R (bt j) v, v⟫_ℂ = ⟪v, (-Complex.I) • R (bt j) v⟫_ℂ at h1
    rw [hγ', inner_smul_left, inner_smul_right] at h1
    have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv0
    exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ hvv h1)
  let μ : Module.Dual ℝ t := bt.constr ℝ (fun j => (γ j).re)
  refine ⟨μ, v, hv, hv0, ?_⟩
  have hb (j) : R (bt j) v = (Complex.I * (μ (bt j) : ℂ)) • v := by
    have h2 : R (bt j) v = Complex.I • (-Complex.I) • R (bt j) v := by rw [smul_smul]; simp
    rw [h2, hγ', smul_smul, bt.constr_basis, hreal]
  let f1 : t →ₗ[ℝ] V :=
    { toFun := fun u => R u v
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
  let f2 : t →ₗ[ℝ] V :=
    { toFun := fun u => (Complex.I * (μ u : ℂ)) • v
      map_add' := fun a b => by simp [mul_add, add_smul]
      map_smul' := fun r a => by
        simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply]
        rw [← Complex.coe_smul, smul_smul]; ring_nf }
  have hf : f1 = f2 := bt.ext hb
  exact fun u => DFunLike.congr_fun hf u

/-- Every eigenvalue of the Casimir is the value ⟨μ, μ + 2ρ⟩ at some weight μ, hence is
bounded by any bound valid on all weights. -/
theorem casimir_eigenvalue_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ k) (u₀ : t)
    (hreg : ∀ α ∈ roots br k t, α u₀ ≠ 0) (Φ : Finset (Module.Dual ℝ t))
    (hΦ : ∀ α, α ∈ Φ ↔ α ∈ roots br k t ∧ 0 < α u₀)
    (s : Module.Dual ℝ t → t) (hs : ∀ μ (u : t), ⟪(s μ : L), (u : L)⟫_ℝ = μ u) (c : ℝ)
    (hc : ∀ μ : Module.Dual ℝ t,
      (∃ v : V, v ≠ 0 ∧ ∀ u : t, R u v = (Complex.I * (μ u : ℂ)) • v) →
      μ (s μ) + ∑ α ∈ Φ, α (s μ) ≤ c)
    (lam : ℝ) (v₀ : V) (hv₀ : v₀ ≠ 0) (hlam : casimir R b v₀ = (lam : ℂ) • v₀) : lam ≤ c := by
  classical
  let C := casimir R b
  let E : Submodule ℂ V := LinearMap.ker ((C : V →ₗ[ℂ] V) - (lam : ℂ) • LinearMap.id)
  have memE (v : V) : v ∈ E ↔ C v = (lam : ℂ) • v := by
    simp [E, sub_eq_zero]
  have Einv (x : L) (hx : x ∈ k) (v : V) (hv : v ∈ E) : R x v ∈ E := by
    apply (memE _).mpr
    have := DFunLike.congr_fun (casimir_comm R d hR b x hx) v
    change R x (C v) = C (R x v) at this
    rw [← this, (memE v).mp hv, map_smul]
  have hE : E ≠ ⊥ := fun h => hv₀ ((Submodule.mem_bot ℂ).mp (h ▸ (memE v₀).mpr hlam))
  -- the largest value of the chamber point among weights in E
  let Sm : Set ℝ := {m | ∃ v ∈ E, v ≠ 0 ∧ R u₀ v = (Complex.I * (m : ℂ)) • v}
  have Sne : Sm.Nonempty := by
    obtain ⟨μ, v, hv, hv0, hw⟩ := exists_weight R d hR hsk E hE (fun u hu v hv => Einv u (d.tk hu) v hv)
    exact ⟨μ u₀, v, hv, hv0, hw u₀⟩
  have Sfin : Sm.Finite := by
    have hf := Module.End.finite_hasEigenvalue ((R u₀ : V →L[ℂ] V) : V →ₗ[ℂ] V)
    have hinj : Function.Injective (fun m : ℝ => Complex.I * (m : ℂ)) := fun a b h =>
      Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h)
    refine (hf.preimage hinj.injOn).subset ?_
    rintro m ⟨v, _, hv0, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩
  obtain ⟨m, ⟨vm, hvmE, hvm0, hvm⟩, hmax⟩ := Set.exists_max_image Sm id Sfin Sne
  let E' : Submodule ℂ V := E ⊓ LinearMap.ker (((R u₀ : V →L[ℂ] V) : V →ₗ[ℂ] V) -
    (Complex.I * (m : ℂ)) • LinearMap.id)
  have memE' (v : V) : v ∈ E' ↔ v ∈ E ∧ R u₀ v = (Complex.I * (m : ℂ)) • v := by
    simp [E', sub_eq_zero]
  have hE' : E' ≠ ⊥ := fun h => hvm0 ((Submodule.mem_bot ℂ).mp (h ▸ (memE' vm).mpr ⟨hvmE, hvm⟩))
  have E'inv (u : L) (hu : u ∈ t) (v : V) (hv : v ∈ E') : R u v ∈ E' := by
    obtain ⟨h1, h2⟩ := (memE' v).mp hv
    refine (memE' _).mpr ⟨Einv u (d.tk hu) v h1, ?_⟩
    rw [torus_comm R d hR hsk _ _ u₀.prop hu, h2, map_smul]
  obtain ⟨μ, v, hvE', hv0, hw⟩ := exists_weight R d hR hsk E' hE' E'inv
  obtain ⟨hvE, hvm'⟩ := (memE' v).mp hvE'
  have hμm : μ u₀ = m := by
    have := (hw u₀).symm.trans hvm'
    have := smul_left_injective ℂ hv0 this
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero this)
  obtain ⟨bt, x, y, b', hxy, hb1, hb2⟩ := exists_adapted_basis d u₀ hreg Φ hΦ
  -- commutation of torus elements past root vectors
  have move (u : t) (z z' : L) (hz : z ∈ k) (a : ℝ) (hbr : br u z = a • z') :
      R u (R z v) = (Complex.I * (μ u : ℂ)) • R z v + (a : ℂ) • R z' v := by
    have h1 := DFunLike.congr_fun (hR u (d.tk u.prop) z hz) v
    rw [hbr, map_smul] at h1
    change a • R z' v = R u (R z v) - R z (R u v) at h1
    rw [hw u, map_smul, ← Complex.coe_smul] at *
    rw [h1]; abel
  -- raising operators kill the extremal vector
  have raise (α : Φ) : R (x α) v = Complex.I • R (y α) v := by
    obtain ⟨hx, hy, hp, hn⟩ := hxy α
    by_contra hne
    let w := R (x α) v - Complex.I • R (y α) v
    have hw0 : w ≠ 0 := sub_ne_zero.mpr hne
    have hwE : w ∈ E := E.sub_mem (Einv _ hx v hvE) (E.smul_mem _ (Einv _ hy v hvE))
    have hwu : R u₀ w = (Complex.I * ((m + α.val u₀ : ℝ) : ℂ)) • w := by
      change R u₀ (R (x α) v - Complex.I • R (y α) v) = _
      rw [map_sub, map_smul, move u₀ _ _ hx _ (hp u₀).1, move u₀ _ _ hy _ (hp u₀).2, hμm]
      simp only [w, smul_sub, smul_add, smul_smul, Complex.ofReal_add, Complex.ofReal_neg]
      match_scalars
      · ring
      · linear_combination (α.val u₀ : ℂ) * Complex.I_mul_I
    have : m + α.val u₀ ≤ m := hmax _ ⟨w, hwE, hw0, hwu⟩
    have hpos := ((hΦ α.val).mp α.prop).2
    linarith
  -- the value of the Casimir on the extremal vector
  have torusTerm (j) : R (b' (.inl j)) (R (b' (.inl j)) v) = (-(μ (bt j) ^ 2 : ℝ) : ℂ) • v := by
    rw [hb1 j, hw, map_smul, hw, smul_smul]
    congr 1
    push_cast
    linear_combination (μ (bt j) : ℂ) ^ 2 * Complex.I_mul_I
  have planeTerm (α : Φ) : R (b' (.inr (α, false))) (R (b' (.inr (α, false))) v) +
      R (b' (.inr (α, true))) (R (b' (.inr (α, true))) v) = (-(α.val (s μ) : ℝ) : ℂ) • v := by
    obtain ⟨hx, hy, hp, hn⟩ := hxy α
    rw [(hb2 α).1, (hb2 α).2]
    let H : t := ⟨br (x α) (y α), hp.br_mem d hx hy⟩
    have hH : μ H = α.val (s μ) := by
      rw [← hs μ H]
      exact ((hp.inner_br d (s μ)).2).trans (by rw [hn, mul_one])
    have hbr := DFunLike.congr_fun (hR _ hx _ hy) v
    change R (br (x α) (y α)) v = R (x α) (R (y α) v) - R (y α) (R (x α) v) at hbr
    have hHv : R (br (x α) (y α)) v = (Complex.I * (μ H : ℂ)) • v := hw H
    have hy' : R (y α) v = (-Complex.I) • R (x α) v := by
      rw [raise α, smul_smul]; simp
    have e1 : R (x α) (R (x α) v) = Complex.I • R (x α) (R (y α) v) := by
      rw [← map_smul, ← raise α]
    have e2 : R (y α) (R (y α) v) = (-Complex.I) • R (y α) (R (x α) v) := by
      rw [← map_smul, ← hy']
    rw [e1, e2, ← hH]
    have : Complex.I • R (x α) (R (y α) v) + (-Complex.I) • R (y α) (R (x α) v) =
        Complex.I • (R (x α) (R (y α) v) - R (y α) (R (x α) v)) := by module
    rw [this, ← hbr, hHv, smul_smul]
    congr 1
    push_cast
    linear_combination (μ H : ℂ) * Complex.I_mul_I
  have hCv : C v = ((μ (s μ) + ∑ α ∈ Φ, α (s μ) : ℝ) : ℂ) • v := by
    change casimir R b v = _
    rw [casimir_eq R b b']
    have hsum : (∑ i, R (b' i) * R (b' i)) v = ∑ i, R (b' i) (R (b' i) v) := by
      simp only [FunLike.coe_sum, Finset.sum_apply]; rfl
    change -((∑ i, R (b' i) * R (b' i)) v) = _
    rw [hsum, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simp_rw [torusTerm, fun α : Φ => (add_comm _ _).trans (planeTerm α), ← Finset.sum_smul, ← add_smul,
      ← neg_smul]
    congr 1
    have ht : ∑ j, μ (bt j) ^ 2 = μ (s μ) := by
      have h1 (j) : μ (bt j) = ⟪s μ, bt j⟫_ℝ := (hs μ (bt j)).symm
      simp_rw [h1, bt.sum_sq_inner_left, ← real_inner_self_eq_norm_sq]
      exact hs μ (s μ)
    have hΦs : ∑ α : Φ, α.val (s μ) = ∑ α ∈ Φ, α (s μ) := Finset.sum_coe_sort Φ (fun α => α (s μ))
    rw [← ht, ← hΦs]
    push_cast
    simp only [Finset.sum_neg_distrib]
    ring
  have hval : (lam : ℂ) = ((μ (s μ) + ∑ α ∈ Φ, α (s μ) : ℝ) : ℂ) :=
    smul_left_injective ℂ hv0 (((memE v).mp hvE).symm.trans hCv)
  rw [Complex.ofReal_injective hval]
  exact hc μ ⟨v, hv0, hw⟩

/-- For any weight vector, the Casimir quadratic form dominates ⟨μ, μ + 2ρ⟩. -/
theorem weight_le_casimir {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ k) (u₀ : t)
    (hreg : ∀ α ∈ roots br k t, α u₀ ≠ 0) (Φ : Finset (Module.Dual ℝ t))
    (hΦ : ∀ α, α ∈ Φ ↔ α ∈ roots br k t ∧ 0 < α u₀)
    (s : Module.Dual ℝ t → t) (hs : ∀ μ (u : t), ⟪(s μ : L), (u : L)⟫_ℝ = μ u)
    (μ : Module.Dual ℝ t) (v : V) (hw : ∀ u : t, R u v = (Complex.I * (μ u : ℂ)) • v) :
    (μ (s μ) + ∑ α ∈ Φ, α (s μ)) * ‖v‖ ^ 2 ≤ RCLike.re ⟪casimir R b v, v⟫_ℂ := by
  classical
  obtain ⟨bt, x, y, b', hxy, hb1, hb2⟩ := exists_adapted_basis d u₀ hreg Φ hΦ
  have hsum : (∑ i, R (b' i) * R (b' i)) v = ∑ i, R (b' i) (R (b' i) v) := by
    simp only [FunLike.coe_sum, Finset.sum_apply]; rfl
  have hre : RCLike.re ⟪casimir R b v, v⟫_ℂ = ∑ i, ‖R (b' i) v‖ ^ 2 := by
    rw [casimir_eq R b b']
    change RCLike.re ⟪-((∑ i, R (b' i) * R (b' i)) v), v⟫_ℂ = _
    rw [hsum, inner_neg_left, sum_inner, map_neg, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsk _ (b' i).prop, map_neg, neg_neg, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hre, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have torusTerm (j) : ‖R (b' (.inl j)) v‖ ^ 2 = μ (bt j) ^ 2 * ‖v‖ ^ 2 := by
    rw [hb1 j, hw, norm_smul, mul_pow]
    congr 1
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have planeTerm (α : Φ) : α.val (s μ) * ‖v‖ ^ 2 ≤
      ‖R (b' (.inr (α, true))) v‖ ^ 2 + ‖R (b' (.inr (α, false))) v‖ ^ 2 := by
    obtain ⟨hx, hy, hp, hn⟩ := hxy α
    rw [(hb2 α).1, (hb2 α).2]
    let H : t := ⟨br (x α) (y α), hp.br_mem d hx hy⟩
    have hH : μ H = α.val (s μ) := by
      rw [← hs μ H]
      exact ((hp.inner_br d (s μ)).2).trans (by rw [hn, mul_one])
    have hbr := DFunLike.congr_fun (hR _ hx _ hy) v
    change R (br (x α) (y α)) v = R (x α) (R (y α) v) - R (y α) (R (x α) v) at hbr
    have hHv : R (br (x α) (y α)) v = (Complex.I * (μ H : ℂ)) • v := hw H
    set z := ⟪R (x α) v, R (y α) v⟫_ℂ with hz
    have h1 : ⟪R (br (x α) (y α)) v, v⟫_ℂ = z - (starRingEnd ℂ) z := by
      have e1 : ⟪R (x α) (R (y α) v), v⟫_ℂ = -⟪R (y α) v, R (x α) v⟫_ℂ := hsk _ hx _ _
      have e2 : ⟪R (y α) (R (x α) v), v⟫_ℂ = -⟪R (x α) v, R (y α) v⟫_ℂ := hsk _ hy _ _
      have e3 : (starRingEnd ℂ) z = ⟪R (y α) v, R (x α) v⟫_ℂ := inner_conj_symm _ _
      rw [hbr, inner_sub_left, e1, e2, e3]
      ring
    have h2 : ⟪R (br (x α) (y α)) v, v⟫_ℂ = -(Complex.I * (μ H : ℂ)) * (‖v‖ ^ 2 : ℝ) := by
      rw [hHv, inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp
    have h3 : 2 * z.im = -(μ H * ‖v‖ ^ 2) := by
      have h4 := congrArg Complex.im (h1.symm.trans h2)
      simp only [Complex.sub_im, Complex.conj_im, Complex.neg_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.mul_re] at h4
      linarith
    have h5 : 0 ≤ ‖R (x α) v - Complex.I • R (y α) v‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_I, one_mul, inner_smul_right, ← hz] at h5
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub] at h5
    rw [← hH]
    linarith
  have ht : ∑ j, μ (bt j) ^ 2 = μ (s μ) := by
    have h1 (j) : μ (bt j) = ⟪s μ, bt j⟫_ℝ := (hs μ (bt j)).symm
    simp_rw [h1, bt.sum_sq_inner_left, ← real_inner_self_eq_norm_sq]
    exact hs μ (s μ)
  have hΦs : ∑ α : Φ, α.val (s μ) = ∑ α ∈ Φ, α (s μ) := Finset.sum_coe_sort Φ (fun α => α (s μ))
  simp_rw [torusTerm, ← Finset.sum_mul, ht]
  rw [add_mul, ← hΦs, Finset.sum_mul]
  exact add_le_add_right (Finset.sum_le_sum fun α _ => planeTerm α) _

/-- The Casimir is bounded above by any bound on ⟨μ, μ + 2ρ⟩ over all weights μ. -/
theorem casimir_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ k) (u₀ : t)
    (hreg : ∀ α ∈ roots br k t, α u₀ ≠ 0) (Φ : Finset (Module.Dual ℝ t))
    (hΦ : ∀ α, α ∈ Φ ↔ α ∈ roots br k t ∧ 0 < α u₀)
    (s : Module.Dual ℝ t → t) (hs : ∀ μ (u : t), ⟪(s μ : L), (u : L)⟫_ℝ = μ u) (c : ℝ)
    (hc : ∀ μ : Module.Dual ℝ t,
      (∃ v : V, v ≠ 0 ∧ ∀ u : t, R u v = (Complex.I * (μ u : ℂ)) • v) →
      μ (s μ) + ∑ α ∈ Φ, α (s μ) ≤ c) :
    ((c : ℂ) • (1 : V →L[ℂ] V) - casimir R b).IsPositive := by
  let T : V →ₗ[ℂ] V := ((c : ℂ) • (1 : V →L[ℂ] V) - casimir R b : V →L[ℂ] V)
  have hT : T.IsSymmetric := by
    intro v w
    change ⟪(c : ℂ) • v - casimir R b v, w⟫_ℂ = ⟪v, (c : ℂ) • w - casimir R b w⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, casimir_symm R hsk]
    simp
  refine ⟨hT, fun x => nonneg_of_eigenvalues hT (fun a v hv0 hv => ?_) x⟩
  have hv' : (c : ℂ) • v - casimir R b v = (a : ℂ) • v := hv
  have hC : casimir R b v = ((c - a : ℝ) : ℂ) • v := by
    rw [Complex.ofReal_sub, sub_smul, ← hv']; abel
  have := casimir_eigenvalue_le R d hR hsk b u₀ hreg Φ hΦ s hs c hc (c - a) v hv0 hC
  linarith

end Rep

end CartanDetection.ToralCasimir
