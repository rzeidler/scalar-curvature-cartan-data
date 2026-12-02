module
public import CartanDetection.Lib.Scalar
public import CartanDetection.Lib.SpinTransport
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import CartanDetection.Lib.SpinCasimir
public import CartanDetection.Lib.ToralCasimir
public import Mathlib.Algebra.Order.Star.Real

/-! Leaf lemmas for the weight-hull inclusion: finite-dimensional separation in a dual space, existence
of an adapted rotation frame of 𝔭 for the isotropy torus, and the support function of the
spin weights. -/
@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace
namespace CartanDetection

/-! ### Separation in the dual of a finite-dimensional space -/

/-- If a covector is dominated, in every direction, by some element of a finite set of
covectors, then it lies in the convex hull of that set. No topology on the dual is used
in the statement. -/
theorem mem_convexHull_of_forall_exists_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {S : Set (Module.Dual ℝ V)} (hS : S.Finite) (μ : Module.Dual ℝ V)
    (h : ∀ H : V, ∃ l ∈ S, μ H ≤ l H) : μ ∈ convexHull ℝ S := by
  by_contra hμ
  let e : Module.Dual ℝ V ≃ₗ[ℝ] (Fin (Module.finrank ℝ (Module.Dual ℝ V)) → ℝ) :=
    (Module.finBasis ℝ (Module.Dual ℝ V)).equivFun
  have hne : e μ ∉ convexHull ℝ (e '' S) := by
    change e μ ∉ convexHull ℝ (e.toLinearMap '' S)
    rw [← LinearMap.image_convexHull e.toLinearMap S]
    rintro ⟨ν, hν, hνμ⟩
    exact hμ (e.injective hνμ ▸ hν)
  obtain ⟨f, s, hf, hs⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (hS.image e)).isClosed hne
  let g : Module.Dual ℝ (Module.Dual ℝ V) := f.toLinearMap ∘ₗ e.toLinearMap
  let H : V := (Module.evalEquiv ℝ V).symm g
  have hH (l : Module.Dual ℝ V) : l H = f (e l) := Module.apply_evalEquiv_symm_apply ℝ V l g
  obtain ⟨l, hl, hle⟩ := h H
  have h1 := hf (e l) (subset_convexHull ℝ _ ⟨l, hl, rfl⟩)
  rw [hH, hH] at hle
  linarith

/-- `Finset` version of `mem_convexHull_of_forall_exists_le`. -/
theorem mem_convexHull_finset_of_forall_exists_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : Finset (Module.Dual ℝ V)) (μ : Module.Dual ℝ V)
    (h : ∀ H : V, ∃ l ∈ S, μ H ≤ l H) : μ ∈ convexHull ℝ (S : Set (Module.Dual ℝ V)) :=
  mem_convexHull_of_forall_exists_le S.finite_toSet μ fun H => by simpa using h H

/-! ### Simultaneous normal form of a torus acting by skew operators -/

section Abstract
open ToralCasimir
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {br : L →ₗ[ℝ] L →ₗ[ℝ] L} {k t : Submodule ℝ L}

/-- Every nonzero torus-invariant subspace contains a nonzero vector fixed by the torus
or a rotation pair of nonzero speed. Unlike `ToralCasimir.exists_pair` the subspace need
not lie in `k`. -/
theorem exists_fixed_or_pair (d : ToralData br k t) (W : Submodule ℝ L) (hW : W ≠ ⊥)
    (hinv : ∀ u ∈ t, ∀ w ∈ W, br u w ∈ W) :
    (∃ w ∈ W, w ≠ 0 ∧ ∀ u : t, br u w = 0) ∨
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
  by_cases hex : ∃ j, γ j ≠ 0
  swap
  · left
    push Not at hex
    refine ⟨w, hwW, hw0, fun u => ?_⟩
    have hz (j) : A j w = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [sq, hγ', hex, zero_smul, inner_zero_right, neg_zero]
    have hl : (br.flip w) ∘ₗ t.subtype = 0 := bt.ext fun j => hz j
    exact DFunLike.congr_fun hl u
  right
  obtain ⟨j₀, hj₀⟩ := hex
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

/-- Normal form with arbitrary finite index types (the form in which the induction runs). -/
theorem exists_rotation_family_aux (d : ToralData br k t) : ∀ (n : ℕ) (W : Submodule ℝ L),
    Module.finrank ℝ W = n → (∀ u ∈ t, ∀ w ∈ W, br u w ∈ W) →
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (θ : ι → Module.Dual ℝ t)
      (f : (ι × Bool) ⊕ κ → L), Orthonormal ℝ f ∧ Submodule.span ℝ (Set.range f) = W ∧
      (∀ i, Pair br t (θ i) (f (.inl (i, false))) (f (.inl (i, true)))) ∧
      ∀ (u : t) (j : κ), br u (f (.inr j)) = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hinv
  by_cases hW : W = ⊥
  · refine ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, fun m => 0, ?_, ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      rintro (⟨i, _⟩ | j)
      · exact i.elim
      · exact j.elim
    · rw [hW, Submodule.span_eq_bot]
      rintro _ ⟨m, rfl⟩
      rfl
    · intro i; exact i.elim
    · intro u j; exact j.elim
  rcases exists_fixed_or_pair d W hW hinv with ⟨w, hwW, hw0, hfix⟩ | ⟨α, x₀, y₀, hα, hx₀W, hy₀W, hx₀, hp₀⟩
  · -- split off a fixed unit vector
    have hnz : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    let z : L := ‖w‖⁻¹ • w
    have hzW : z ∈ W := W.smul_mem _ hwW
    have hz1 : ⟪z, z⟫_ℝ = 1 := by
      simp only [z, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
      field_simp
    have hzfix (u : t) : br u z = 0 := by simp only [z, map_smul, hfix u, smul_zero]
    let W' : Submodule ℝ L := W ⊓ LinearMap.ker (innerₛₗ ℝ z)
    have memW' (v : L) : v ∈ W' ↔ v ∈ W ∧ ⟪z, v⟫_ℝ = 0 := by
      simp only [W', Submodule.mem_inf, LinearMap.mem_ker, innerₛₗ_apply_apply]
    have hlt : W' < W := lt_of_le_of_ne inf_le_left fun h => by
      have := (memW' z).mp (h ▸ hzW)
      rw [hz1] at this
      exact one_ne_zero this.2
    have hinv' : ∀ u ∈ t, ∀ v ∈ W', br u v ∈ W' := fun u hu v hv => by
      obtain ⟨h1, h2⟩ := (memW' v).mp hv
      refine (memW' _).mpr ⟨hinv u hu v h1, ?_⟩
      have := d.adSkew u z v
      rw [hzfix ⟨u, hu⟩, inner_zero_left] at this
      linarith
    obtain ⟨ι, κ, _, _, θ, f, hf, hsp, hrot, hfx⟩ :=
      ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) W' rfl hinv'
    have hfW' (m) : f m ∈ W' := hsp ▸ Submodule.subset_span ⟨m, rfl⟩
    have hzf (m) : ⟪z, f m⟫_ℝ = 0 := ((memW' _).mp (hfW' m)).2
    have hfz (m) : ⟪f m, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact hzf m
    have hf' := orthonormal_iff_ite.mp hf
    have hzn : ‖z‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hz1, one_pow]
    let f' : (ι × Bool) ⊕ Option κ → L :=
      Sum.elim (fun q => f (.inl q)) (fun o => o.elim z (fun j => f (.inr j)))
    refine ⟨ι, Option κ, inferInstance, inferInstance, θ, f', ?_, ?_, hrot, ?_⟩
    · classical
      rw [orthonormal_iff_ite]
      rintro (q | _ | j) (q' | _ | j') <;>
        simp [f', hzn, hzf, hfz, hf']
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨(q | _ | j), rfl⟩
        · exact ((memW' _).mp (hfW' _)).1
        · exact hzW
        · exact ((memW' _).mp (hfW' _)).1
      · intro v hv
        have hsub : Submodule.span ℝ (Set.range f) ≤ Submodule.span ℝ (Set.range f') := by
          rw [Submodule.span_le]
          rintro _ ⟨(q | j), rfl⟩
          · exact Submodule.subset_span ⟨.inl q, rfl⟩
          · exact Submodule.subset_span ⟨.inr (some j), rfl⟩
        have hv' : v - ⟪z, v⟫_ℝ • z ∈ W' := (memW' _).mpr
          ⟨W.sub_mem hv (W.smul_mem _ hzW), by rw [inner_sub_right, inner_smul_right, hz1]; ring⟩
        have h1 : v - ⟪z, v⟫_ℝ • z ∈ Submodule.span ℝ (Set.range f') := hsub (hsp ▸ hv')
        have h2 : ⟪z, v⟫_ℝ • z ∈ Submodule.span ℝ (Set.range f') :=
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr none, rfl⟩)
        have := Submodule.add_mem _ h1 h2
        rwa [sub_add_cancel] at this
    · rintro u (_ | j)
      · exact hzfix u
      · exact hfx u j
  · -- split off a rotation plane
    have hnz : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
    let x : L := ‖x₀‖⁻¹ • x₀
    let y : L := ‖x₀‖⁻¹ • y₀
    have hp : Pair br t α x y := hp₀.smul _
    have hxW : x ∈ W := W.smul_mem _ hx₀W
    have hyW : y ∈ W := W.smul_mem _ hy₀W
    have hx1 : ⟪x, x⟫_ℝ = 1 := by
      simp only [x, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
      field_simp
    have hy1 : ⟪y, y⟫_ℝ = 1 := (hp.norm_eq d hα).symm.trans hx1
    have hxy : ⟪x, y⟫_ℝ = 0 := hp.orth d hα
    have hyx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hxy
    let W' : Submodule ℝ L := W ⊓ (LinearMap.ker (innerₛₗ ℝ x) ⊓ LinearMap.ker (innerₛₗ ℝ y))
    have memW' (v : L) : v ∈ W' ↔ v ∈ W ∧ ⟪x, v⟫_ℝ = 0 ∧ ⟪y, v⟫_ℝ = 0 := by
      simp only [W', Submodule.mem_inf, LinearMap.mem_ker, innerₛₗ_apply_apply]
    have hlt : W' < W := lt_of_le_of_ne inf_le_left fun h => by
      have := (memW' x).mp (h ▸ hxW)
      rw [hx1] at this
      exact one_ne_zero this.2.1
    have hinv' : ∀ u ∈ t, ∀ v ∈ W', br u v ∈ W' := fun u hu v hv => by
      obtain ⟨h1, h2, h3⟩ := (memW' v).mp hv
      refine (memW' _).mpr ⟨hinv u hu v h1, ?_, ?_⟩
      · have := d.adSkew u x v
        rw [(hp ⟨u, hu⟩).1, inner_smul_left, h3] at this
        simp only [conj_trivial, mul_zero] at this
        linarith
      · have := d.adSkew u y v
        rw [(hp ⟨u, hu⟩).2, inner_smul_left, h2] at this
        simp only [conj_trivial, mul_zero] at this
        linarith
    obtain ⟨ι, κ, _, _, θ, f, hf, hsp, hrot, hfx⟩ :=
      ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) W' rfl hinv'
    have hfW' (m) : f m ∈ W' := hsp ▸ Submodule.subset_span ⟨m, rfl⟩
    have hxf (m) : ⟪x, f m⟫_ℝ = 0 := ((memW' _).mp (hfW' m)).2.1
    have hfxx (m) : ⟪f m, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hxf m
    have hyf (m) : ⟪y, f m⟫_ℝ = 0 := ((memW' _).mp (hfW' m)).2.2
    have hfy (m) : ⟪f m, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hyf m
    have hf' := orthonormal_iff_ite.mp hf
    have hxn : ‖x‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hx1, one_pow]
    have hyn : ‖y‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hy1, one_pow]
    let f' : (Option ι × Bool) ⊕ κ → L :=
      Sum.elim (fun q => q.1.elim (bif q.2 then y else x) (fun i => f (.inl (i, q.2))))
        (fun j => f (.inr j))
    refine ⟨Option ι, κ, inferInstance, inferInstance, fun o => o.elim α θ, f', ?_, ?_, ?_, hfx⟩
    · classical
      rw [orthonormal_iff_ite]
      rintro (⟨_ | i, _ | _⟩ | j) (⟨_ | i', _ | _⟩ | j') <;>
        simp [f', hxn, hyn, hxy, hyx, hxf, hfxx, hyf, hfy, hf']
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨(⟨_ | i, _ | _⟩ | j), rfl⟩
        · exact hxW
        · exact hyW
        · exact ((memW' _).mp (hfW' _)).1
        · exact ((memW' _).mp (hfW' _)).1
        · exact ((memW' _).mp (hfW' _)).1
      · intro v hv
        have hsub : Submodule.span ℝ (Set.range f) ≤ Submodule.span ℝ (Set.range f') := by
          rw [Submodule.span_le]
          rintro _ ⟨(⟨i, c⟩ | j), rfl⟩
          · exact Submodule.subset_span ⟨.inl (some i, c), rfl⟩
          · exact Submodule.subset_span ⟨.inr j, rfl⟩
        have hv' : v - ⟪x, v⟫_ℝ • x - ⟪y, v⟫_ℝ • y ∈ W' := (memW' _).mpr
          ⟨W.sub_mem (W.sub_mem hv (W.smul_mem _ hxW)) (W.smul_mem _ hyW),
            by simp only [inner_sub_right, inner_smul_right, hx1, hxy]; ring,
            by simp only [inner_sub_right, inner_smul_right, hy1, hyx]; ring⟩
        have h1 : v - ⟪x, v⟫_ℝ • x - ⟪y, v⟫_ℝ • y ∈ Submodule.span ℝ (Set.range f') :=
          hsub (hsp ▸ hv')
        have h2 : ⟪x, v⟫_ℝ • x ∈ Submodule.span ℝ (Set.range f') :=
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl (none, false), rfl⟩)
        have h3 : ⟪y, v⟫_ℝ • y ∈ Submodule.span ℝ (Set.range f') :=
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl (none, true), rfl⟩)
        have := Submodule.add_mem _ (Submodule.add_mem _ h1 h3) h2
        rwa [sub_add_cancel, sub_add_cancel] at this
    · rintro (_ | i)
      · exact hp
      · exact hrot i

/-- Simultaneous normal form: a torus-invariant subspace `W` of the ambient Lie algebra
has an orthonormal basis consisting of rotation pairs and of vectors fixed by the torus. -/
theorem exists_rotation_family (d : ToralData br k t) (W : Submodule ℝ L)
    (hinv : ∀ u ∈ t, ∀ w ∈ W, br u w ∈ W) :
    ∃ (r q : ℕ) (θ : Fin r → Module.Dual ℝ t) (f : (Fin r × Bool) ⊕ Fin q → L),
      Orthonormal ℝ f ∧ Submodule.span ℝ (Set.range f) = W ∧
      (∀ i, Pair br t (θ i) (f (.inl (i, false))) (f (.inl (i, true)))) ∧
      ∀ (u : t) (j : Fin q), br u (f (.inr j)) = 0 := by
  obtain ⟨ι, κ, _, _, θ, f, hf, hsp, hrot, hfx⟩ := exists_rotation_family_aux d _ W rfl hinv
  let eι := Fintype.equivFin ι
  let eκ := Fintype.equivFin κ
  let E : (Fin (Fintype.card ι) × Bool) ⊕ Fin (Fintype.card κ) ≃ (ι × Bool) ⊕ κ :=
    Equiv.sumCongr (Equiv.prodCongr eι.symm (Equiv.refl Bool)) eκ.symm
  refine ⟨_, _, θ ∘ eι.symm, f ∘ E, hf.comp _ E.injective, ?_, fun i => hrot _, fun u j => hfx u _⟩
  rw [E.surjective.range_comp, hsp]

/-- Nuclear-norm comparison: if `A` is in rotation normal form with speeds `a` in an
orthonormal basis of `p`, then the speeds `c` of any orthonormal family of `A`-rotated
pairs in `p` have total absolute value at most that of `a`. -/
theorem sum_abs_speed_le {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]
    {p : Submodule ℝ L} (e : OrthonormalBasis ((ι × Bool) ⊕ κ) ℝ p) (A : L →ₗ[ℝ] L) (a : ι → ℝ)
    (h1 : ∀ i, A (e (.inl (i, false))) = a i • (e (.inl (i, true)) : L))
    (h2 : ∀ i, A (e (.inl (i, true))) = -(a i) • (e (.inl (i, false)) : L))
    (h3 : ∀ j, A (e (.inr j)) = 0)
    (x y : J → L) (hx : ∀ j, x j ∈ p)
    (hxy : Orthonormal ℝ (fun q : J × Bool => bif q.2 then y q.1 else x q.1))
    (c : J → ℝ) (hc : ∀ j, A (x j) = c j • y j) :
    ∑ j, |c j| ≤ ∑ i, |a i| := by
  classical
  let ef (i : ι) : L := e (.inl (i, false))
  let et (i : ι) : L := e (.inl (i, true))
  have hy1 (j) : ⟪y j, y j⟫_ℝ = 1 := by
    have := (orthonormal_iff_ite.mp hxy) (j, true) (j, true)
    simpa using this
  have exp (v : L) (hv : v ∈ p) :
      A v = ∑ i, a i • (⟪v, ef i⟫_ℝ • et i - ⟪v, et i⟫_ℝ • ef i) := by
    conv_lhs => rw [SpinCasimir.expand' e v hv]
    rw [map_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, map_smul, h1, h2, h3, smul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ef, et]
    module
  have hcj (j) : c j = ∑ i, a i *
      (⟪x j, ef i⟫_ℝ * ⟪y j, et i⟫_ℝ - ⟪x j, et i⟫_ℝ * ⟪y j, ef i⟫_ℝ) := by
    have h : ⟪A (x j), y j⟫_ℝ = c j := by
      rw [hc, inner_smul_left, hy1]; simp
    rw [← h, exp _ (hx j), sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_comm (y j) (et i), real_inner_comm (y j) (ef i)]
    simp
  have bessel (v : L) (hv : ⟪v, v⟫_ℝ = 1) : ∑ j, (⟪x j, v⟫_ℝ ^ 2 + ⟪y j, v⟫_ℝ ^ 2) ≤ 1 := by
    have h := hxy.sum_inner_products_le (x := v) (s := Finset.univ)
    rw [Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Real.norm_eq_abs, sq_abs,
      ← real_inner_self_eq_norm_sq, hv] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
    ring
  have hef (i) : ⟪ef i, ef i⟫_ℝ = 1 :=
    ((orthonormal_iff_ite.mp e.orthonormal) (.inl (i, false)) (.inl (i, false))).trans (by simp)
  have het (i) : ⟪et i, et i⟫_ℝ = 1 :=
    ((orthonormal_iff_ite.mp e.orthonormal) (.inl (i, true)) (.inl (i, true))).trans (by simp)
  have key (j) : |c j| ≤ ∑ i, |a i| * ((⟪x j, ef i⟫_ℝ ^ 2 + ⟪y j, ef i⟫_ℝ ^ 2
      + (⟪x j, et i⟫_ℝ ^ 2 + ⟪y j, et i⟫_ℝ ^ 2)) / 2) := by
    rw [hcj]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (⟪x j, ef i⟫_ℝ + ⟪y j, et i⟫_ℝ), sq_nonneg (⟪x j, et i⟫_ℝ - ⟪y j, ef i⟫_ℝ)]
    · nlinarith [sq_nonneg (⟪x j, ef i⟫_ℝ - ⟪y j, et i⟫_ℝ), sq_nonneg (⟪x j, et i⟫_ℝ + ⟪y j, ef i⟫_ℝ)]
  calc ∑ j, |c j| ≤ ∑ j, ∑ i, |a i| * ((⟪x j, ef i⟫_ℝ ^ 2 + ⟪y j, ef i⟫_ℝ ^ 2
          + (⟪x j, et i⟫_ℝ ^ 2 + ⟪y j, et i⟫_ℝ ^ 2)) / 2) := Finset.sum_le_sum fun j _ => key j
    _ = ∑ i, |a i| * ((∑ j, (⟪x j, ef i⟫_ℝ ^ 2 + ⟪y j, ef i⟫_ℝ ^ 2)
          + ∑ j, (⟪x j, et i⟫_ℝ ^ 2 + ⟪y j, et i⟫_ℝ ^ 2)) / 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ ∑ i, |a i| := Finset.sum_le_sum fun i _ => by
      have b1 := bessel (ef i) (hef i)
      have b2 := bessel (et i) (het i)
      have := abs_nonneg (a i)
      nlinarith

end Abstract

/-! ### Adapted frames of 𝔭 and the spin weights -/

variable {X : SymmetricSpace} (P : Presentation X)

/-- The data quantified over in `spinWeights`: a `P.B`-orthonormal basis of 𝔭 made of
rotation planes for the isotropy torus, with speeds `θ`, and of fixed directions. -/
def IsSpinFrame {r k : ℕ} (θ : Fin r → Weight P)
    (b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))) : Prop :=
  (∀ i j, P.B (b i : P.group.E) (b j : P.group.E) = if i = j then 1 else 0) ∧
  (∀ i, IsRotationPair (θ i) (b (.inl (i, false))) (b (.inl (i, true)))) ∧
  (∀ (u : torusLie P) j, groupBracket P.group u (b (.inr j)) = 0)

/-- The signed half-sum of the speeds of a frame. -/
def signedHalfSum {r : ℕ} (θ : Fin r → Weight P) (ε : Fin r → Bool) : Weight P :=
  (2 : ℝ)⁻¹ • ∑ i, if ε i then θ i else -θ i

theorem mem_spinWeights_iff (μ : Weight P) : μ ∈ spinWeights P ↔
    ∃ (r k : ℕ) (θ : Fin r → Weight P)
      (b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))),
      IsSpinFrame P θ b ∧ ∃ ε : Fin r → Bool, μ = signedHalfSum P θ ε :=
  ⟨fun ⟨r, k, θ, b, h1, h2, h3, ε, hε⟩ => ⟨r, k, θ, b, ⟨h1, h2, h3⟩, ε, hε⟩,
    fun ⟨r, k, θ, b, ⟨h1, h2, h3⟩, ε, hε⟩ => ⟨r, k, θ, b, h1, h2, h3, ε, hε⟩⟩

variable {P}

/-- Every signed half-sum of the speeds of an adapted frame is a spin weight. -/
theorem IsSpinFrame.signedHalfSum_mem {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (h : IsSpinFrame P θ b) (ε : Fin r → Bool) : signedHalfSum P θ ε ∈ spinWeights P :=
  (mem_spinWeights_iff P _).mpr ⟨r, k, θ, b, h, ε, rfl⟩

theorem signedHalfSum_apply {r : ℕ} (θ : Fin r → Weight P) (ε : Fin r → Bool) (H : torusLie P) :
    signedHalfSum P θ ε H = (1 / 2) * ∑ i, if ε i then θ i H else -θ i H := by
  simp only [signedHalfSum, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
    smul_eq_mul, one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

theorem signedHalfSum_apply_le {r : ℕ} (θ : Fin r → Weight P) (ε : Fin r → Bool)
    (H : torusLie P) : signedHalfSum P θ ε H ≤ (1 / 2) * ∑ i, |θ i H| := by
  rw [signedHalfSum_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  split_ifs
  · exact le_abs_self _
  · exact neg_le_abs _

theorem signedHalfSum_sign_apply {r : ℕ} (θ : Fin r → Weight P) (H : torusLie P) :
    signedHalfSum P θ (fun i => decide (0 ≤ θ i H)) H = (1 / 2) * ∑ i, |θ i H| := by
  rw [signedHalfSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 ≤ θ i H
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (not_le.mp h)]

variable (P)

/-- 𝔭 admits an adapted frame for the isotropy torus. -/
theorem exists_spinFrame : ∃ (r k : ℕ) (θ : Fin r → Weight P)
    (b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))), IsSpinFrame P θ b := by
  classical
  obtain ⟨r, q, θ, f, hf, hsp, hrot, hfx⟩ := exists_rotation_family (toralData P) (pB P)
    (fun u hu w hw => bracket_fixed_tangent P u w (torusLie_le P hu) hw)
  have hmem (m) : f m ∈ pB P := hsp ▸ Submodule.subset_span ⟨m, rfl⟩
  let g (m : (Fin r × Bool) ⊕ Fin q) : pB P := ⟨f m, hmem m⟩
  have hon : Orthonormal ℝ g := orthonormal_iff_ite.mpr fun i j => orthonormal_iff_ite.mp hf i j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range g) := by
    intro z _
    have hz : (z : BSpace P) ∈ Submodule.span ℝ (Set.range f) := by rw [hsp]; exact z.prop
    have hfg : Set.range f = (pB P).subtype '' Set.range g := by
      rw [← Set.range_comp]; rfl
    rw [hfg, ← Submodule.map_span] at hz
    obtain ⟨z', hz', hzz⟩ := hz
    exact Subtype.ext hzz ▸ hz'
  let e := OrthonormalBasis.mk hon hspan
  have he (m) : ((e m : pB P) : BSpace P) = f m := by rw [OrthonormalBasis.coe_mk]
  let b : Module.Basis ((Fin r × Bool) ⊕ Fin q) ℝ (sigmaEigenspace P (-1)) := e.toBasis
  have hb (m) : ((b m : sigmaEigenspace P (-1)) : P.group.E) = f m := by
    have : b m = e m := congrFun e.coe_toBasis m
    rw [this]; exact he m
  refine ⟨r, q, θ, b, fun i j => ?_, fun i => ?_, fun u j => ?_⟩
  · rw [hb, hb]
    exact orthonormal_iff_ite.mp hf i j
  · rw [hb, hb]
    exact hrot i
  · rw [hb]
    exact hfx u j

theorem spinWeights_nonempty : (spinWeights P).Nonempty := by
  obtain ⟨r, k, θ, b, h⟩ := exists_spinFrame P
  exact ⟨_, h.signedHalfSum_mem fun _ => true⟩

variable {P}

/-- The total rotation speed of one adapted frame dominates that of any other. -/
theorem IsSpinFrame.sum_abs_le {r k r' k' : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    {θ' : Fin r' → Weight P}
    {b' : Module.Basis ((Fin r' × Bool) ⊕ Fin k') ℝ (sigmaEigenspace P (-1))}
    (h : IsSpinFrame P θ b) (h' : IsSpinFrame P θ' b') (H : torusLie P) :
    ∑ j, |θ' j H| ≤ ∑ i, |θ i H| := by
  classical
  obtain ⟨hb, hrot, hfix⟩ := h
  obtain ⟨hb', hrot', -⟩ := h'
  let f (i : (Fin r × Bool) ⊕ Fin k) : pB P := ⟨(b i : P.group.E), (b i).prop⟩
  have hon : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j => hb i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro z _
    let z' : sigmaEigenspace P (-1) := ⟨z.val, z.prop⟩
    have h1 : (z' : P.group.E) = ∑ i, b.repr z' i • (b i : P.group.E) := by
      have := congrArg Subtype.val (b.sum_repr z')
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have hz : z = ∑ i, b.repr z' i • f i := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact h1
    rw [hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let e := OrthonormalBasis.mk hon hsp
  have he (i) : (e i : BSpace P) = (b i : P.group.E) := by rw [OrthonormalBasis.coe_mk]
  let x (j : Fin r') : BSpace P := (b' (.inl (j, false)) : P.group.E)
  let y (j : Fin r') : BSpace P := (b' (.inl (j, true)) : P.group.E)
  refine sum_abs_speed_le e (bBracket P (H : P.group.E)) (fun i => θ i H) ?_ ?_ ?_ x y
    (fun j => (b' (.inl (j, false))).prop) ?_ (fun j => θ' j H) (fun j => (hrot' j H).1)
  · intro i; rw [he, he]; exact (hrot i H).1
  · intro i; rw [he, he]; exact (hrot i H).2
  · intro j; rw [he]; exact hfix H j
  · rw [orthonormal_iff_ite]
    rintro ⟨j, c⟩ ⟨j', c'⟩
    have := hb' (.inl (j, c)) (.inl (j', c'))
    cases c <;> cases c' <;> refine Eq.trans this ?_ <;> simp

/-- The total rotation speed does not depend on the adapted frame. -/
theorem IsSpinFrame.sum_abs_eq {r k r' k' : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    {θ' : Fin r' → Weight P}
    {b' : Module.Basis ((Fin r' × Bool) ⊕ Fin k') ℝ (sigmaEigenspace P (-1))}
    (h : IsSpinFrame P θ b) (h' : IsSpinFrame P θ' b') (H : torusLie P) :
    ∑ j, |θ' j H| = ∑ i, |θ i H| :=
  le_antisymm (h.sum_abs_le h' H) (h'.sum_abs_le h H)

/-- Support function, upper bound: every spin weight (for any adapted frame) is bounded
in direction `H` by half the total rotation speed of the given frame. -/
theorem IsSpinFrame.le_support {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (h : IsSpinFrame P θ b) (H : torusLie P) :
    ∀ l ∈ spinWeights P, l H ≤ (1 / 2) * ∑ i, |θ i H| := by
  intro l hl
  obtain ⟨r', k', θ', b', h', ε, rfl⟩ := (mem_spinWeights_iff P l).mp hl
  refine (signedHalfSum_apply_le θ' ε H).trans ?_
  exact mul_le_mul_of_nonneg_left (h.sum_abs_le h' H) (by norm_num)

/-- Support function, attainment: the bound is attained by a signed half-sum of the
given frame. -/
theorem IsSpinFrame.exists_support {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (h : IsSpinFrame P θ b) (H : torusLie P) :
    ∃ l ∈ spinWeights P, l H = (1 / 2) * ∑ i, |θ i H| :=
  ⟨_, h.signedHalfSum_mem _, signedHalfSum_sign_apply θ H⟩

/-- A weight dominated in every direction by half the total rotation speed of an adapted
frame lies in the convex hull of the signed half-sums of that frame. -/
theorem IsSpinFrame.mem_convexHull_signedHalfSums {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (_h : IsSpinFrame P θ b) (μ : Weight P) (hμ : ∀ H : torusLie P, μ H ≤ (1 / 2) * ∑ i, |θ i H|) :
    μ ∈ convexHull ℝ (Set.range (signedHalfSum P θ)) :=
  mem_convexHull_of_forall_exists_le (Set.finite_range _) μ fun H =>
    ⟨_, ⟨_, rfl⟩, (hμ H).trans (signedHalfSum_sign_apply θ H).ge⟩

/-- The same with the convex hull of all spin weights. -/
theorem IsSpinFrame.mem_convexHull_spinWeights {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (h : IsSpinFrame P θ b) (μ : Weight P) (hμ : ∀ H : torusLie P, μ H ≤ (1 / 2) * ∑ i, |θ i H|) :
    μ ∈ convexHull ℝ (spinWeights P) :=
  convexHull_mono (by rintro _ ⟨ε, rfl⟩; exact h.signedHalfSum_mem ε)
    (h.mem_convexHull_signedHalfSums μ hμ)

variable (P)

/-- Separation for the spin weights, without any finiteness hypothesis: a weight dominated
in every direction by some spin weight lies in their convex hull. -/
theorem mem_convexHull_spinWeights_of_forall_exists_le (μ : Weight P)
    (h : ∀ H : torusLie P, ∃ l ∈ spinWeights P, μ H ≤ l H) :
    μ ∈ convexHull ℝ (spinWeights P) := by
  obtain ⟨r, k, θ, b, hf⟩ := exists_spinFrame P
  refine hf.mem_convexHull_spinWeights μ fun H => ?_
  obtain ⟨l, hl, hle⟩ := h H
  exact hle.trans (hf.le_support H l hl)

/-- The convex hull of the spin weights is the convex hull of the signed half-sums of
any single adapted frame. -/
theorem convexHull_spinWeights_eq {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (h : IsSpinFrame P θ b) :
    convexHull ℝ (spinWeights P) = convexHull ℝ (Set.range (signedHalfSum P θ)) :=
  le_antisymm
    (convexHull_min (fun l hl => h.mem_convexHull_signedHalfSums l fun H => h.le_support H l hl)
      (convex_convexHull ℝ _))
    (convexHull_mono (by rintro _ ⟨ε, rfl⟩; exact h.signedHalfSum_mem ε))

end CartanDetection
