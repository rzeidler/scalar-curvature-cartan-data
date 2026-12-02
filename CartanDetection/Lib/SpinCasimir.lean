module
public import CartanDetection.Lib.ToralCasimir
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The infinitesimal spin representation of 𝔨 on a Clifford module for 𝔭, written with
explicit Clifford generators for an orthonormal basis: it is a skew-adjoint Lie algebra
representation, its Casimir is the scalar ⅛ ∑ ‖[eᵢ,eⱼ]‖², and its torus weights contain
all signed half-sums of rotation speeds. -/
@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace
namespace CartanDetection.SpinCasimir
open ToralCasimir

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Skew-adjoint Clifford generators: cᵢcⱼ + cⱼcᵢ = −2δᵢⱼ. -/
structure IsClifford (c : ι → V →L[ℂ] V) : Prop where
  anti : ∀ i j, c i * c j + c j * c i = if i = j then -(2 : ℂ) • (1 : V →L[ℂ] V) else 0
  skew : ∀ i (v w : V), ⟪c i v, w⟫_ℂ = -⟪v, c i w⟫_ℂ

section Existence

/-- Block operator (x,y) ↦ (a x, b y) on the orthogonal sum. -/
def blockDiag {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (a b : W →L[ℂ] W) :
    WithLp 2 (W × W) →L[ℂ] WithLp 2 (W × W) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ W W
  e.symm.toContinuousLinearMap ∘L (a.prodMap b) ∘L e.toContinuousLinearMap

/-- The rotation (x,y) ↦ (−y, x). -/
def blockRot (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    WithLp 2 (W × W) →L[ℂ] WithLp 2 (W × W) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ W W
  e.symm.toContinuousLinearMap ∘L
    ((-ContinuousLinearMap.snd ℂ W W).prod (ContinuousLinearMap.fst ℂ W W)) ∘L e.toContinuousLinearMap

theorem blockDiag_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (a b : W →L[ℂ] W)
    (u v : W) : blockDiag a b (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (a u, b v) := rfl

theorem blockRot_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (u v : W) :
    blockRot W (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (-v, u) := rfl

/-- Skew-adjoint Clifford generators exist on a nonzero Hermitian space, for every number
of generators. -/
theorem exists_clifford_fin : ∀ n : ℕ, ∃ (W : Type) (_ : NormedAddCommGroup W)
    (_ : InnerProductSpace ℂ W) (_ : FiniteDimensional ℂ W) (c : Fin n → W →L[ℂ] W),
    Nontrivial W ∧ IsClifford c
  | 0 => ⟨ℂ, inferInstance, inferInstance, inferInstance, fun i => i.elim0, inferInstance,
      ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | n + 1 => by
    obtain ⟨W, _, _, _, c, hW, hc⟩ := exists_clifford_fin n
    let c' : Fin (n + 1) → WithLp 2 (W × W) →L[ℂ] WithLp 2 (W × W) :=
      Fin.lastCases (blockRot W) (fun i => blockDiag (c i) (-c i))
    have hlast : c' (Fin.last n) = blockRot W := Fin.lastCases_last
    have hcast (i : Fin n) : c' i.castSucc = blockDiag (c i) (-c i) := Fin.lastCases_castSucc i
    refine ⟨WithLp 2 (W × W), inferInstance, inferInstance, inferInstance, c', inferInstance, ?_, ?_⟩
    · intro i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          rw [hlast, if_pos rfl]
          apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
          change WithLp.toLp 2 (-u + -u, -v + -v) = WithLp.toLp 2 (-(2 : ℂ) • u, -(2 : ℂ) • v)
          congr 2 <;> module
        | cast j =>
          rw [hlast, hcast, if_neg (Fin.castSucc_ne_last j).symm]
          apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
          change WithLp.toLp 2 (-(-c j v) + c j (-v), c j u + -c j u) = WithLp.toLp 2 (0, 0)
          congr 2 <;> simp
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [hlast, hcast, if_neg (Fin.castSucc_ne_last i)]
          apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
          change WithLp.toLp 2 (c i (-v) + -(-c i v), -c i u + c i u) = WithLp.toLp 2 (0, 0)
          congr 2 <;> simp
        | cast j =>
          rw [hcast, hcast]
          have h := hc.anti i j
          have h1 (x : W) : c i (c j x) + c j (c i x) = (if i = j then -(2 : ℂ) • x else 0) := by
            have := DFunLike.congr_fun h x
            split_ifs at this ⊢ <;> exact this
          apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
          by_cases hij : i = j
          · rw [if_pos (congrArg Fin.castSucc hij)]
            change WithLp.toLp 2 (c i (c j u) + c j (c i u), -c i (-c j v) + -c j (-c i v)) =
              WithLp.toLp 2 (-(2 : ℂ) • u, -(2 : ℂ) • v)
            have a1 := h1 u; have a2 := h1 v
            rw [if_pos hij] at a1 a2
            congr 2
            simpa using a2
          · rw [if_neg (fun h => hij (Fin.castSucc_injective n h))]
            change WithLp.toLp 2 (c i (c j u) + c j (c i u), -c i (-c j v) + -c j (-c i v)) =
              WithLp.toLp 2 (0, 0)
            have a1 := h1 u; have a2 := h1 v
            rw [if_neg hij] at a1 a2
            congr 2
            simpa using a2
    · intro i x y
      rcases x with ⟨u, v⟩
      rcases y with ⟨u', v'⟩
      induction i using Fin.lastCases with
      | last =>
        rw [hlast, blockRot_apply, blockRot_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        simp only [inner_neg_left, inner_neg_right]
        ring
      | cast i =>
        rw [hcast, blockDiag_apply, blockDiag_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        simp only [ContinuousLinearMap.neg_apply, inner_neg_left, inner_neg_right, hc.skew]
        ring

/-- Clifford generators indexed by any finite type. -/
theorem exists_clifford (ι : Type*) [Fintype ι] [DecidableEq ι] : ∃ (W : Type) (_ : NormedAddCommGroup W)
    (_ : InnerProductSpace ℂ W) (_ : FiniteDimensional ℂ W) (c : ι → W →L[ℂ] W),
    Nontrivial W ∧ IsClifford c := by
  obtain ⟨W, i1, i2, i3, c, hW, hc⟩ := exists_clifford_fin (Fintype.card ι)
  let f := Fintype.equivFin ι
  refine ⟨W, i1, i2, i3, fun i => c (f i), hW, ?_, fun i => hc.skew (f i)⟩
  intro i j
  rw [hc.anti]
  by_cases h : i = j
  · rw [if_pos h, if_pos (congrArg f h)]
  · rw [if_neg h, if_neg (fun h' => h (f.injective h'))]

end Existence

section Signs

/-- Commuting complex structures, each anticommuting with an invertible operator that
commutes with the others, have joint eigenvectors for every pattern of signs ±i. -/
theorem exists_sign_vector [Nontrivial V] {r : ℕ} (J g : Fin r → V →L[ℂ] V)
    (hskew : ∀ i (v w : V), ⟪J i v, w⟫_ℂ = -⟪v, J i w⟫_ℂ)
    (hsq : ∀ i (v : V), J i (J i v) = -v)
    (hcomm : ∀ i j (v : V), J i (J j v) = J j (J i v))
    (hg : ∀ i (v : V), g i (g i v) = -v)
    (hanti : ∀ i (v : V), J i (g i v) = -g i (J i v))
    (hpass : ∀ i j, j ≠ i → ∀ v : V, J j (g i v) = g i (J j v))
    (σ : Fin r → Bool) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, J i v = (if σ i then Complex.I else -Complex.I) • v := by
  classical
  let T (i : Fin r) : V →ₗ[ℂ] V := Complex.I • (J i : V →ₗ[ℂ] V)
  have hTs (i) : (T i).IsSymmetric := by
    intro v w
    change ⟪Complex.I • J i v, w⟫_ℂ = ⟪v, Complex.I • J i w⟫_ℂ
    rw [inner_smul_left, inner_smul_right, hskew]
    simp
  have hTc (i j) : T i ∘ₗ T j = T j ∘ₗ T i := by
    apply LinearMap.ext; intro v
    change Complex.I • J i (Complex.I • J j v) = Complex.I • J j (Complex.I • J i v)
    rw [map_smul, map_smul, hcomm]
  obtain ⟨γ, v₀, -, hv₀, hγ⟩ := ToralCasimir.exists_joint_eigenvector T hTs hTc ⊤ top_ne_bot
    (fun _ _ _ => Submodule.mem_top)
  have hγ' (i) : J i v₀ = (-Complex.I * γ i) • v₀ := by
    have h1 : Complex.I • J i v₀ = γ i • v₀ := hγ i
    have h2 : J i v₀ = (-Complex.I) • Complex.I • J i v₀ := by rw [smul_smul]; simp
    rw [h2, h1, smul_smul]
  have hγsq (i) : γ i * γ i = 1 := by
    have h1 := hsq i v₀
    rw [hγ', map_smul, hγ', smul_smul] at h1
    have h2 : (-Complex.I * γ i * (-Complex.I * γ i)) • v₀ = (-1 : ℂ) • v₀ := by rw [h1]; simp
    have h3 := smul_left_injective ℂ hv₀ h2
    linear_combination -h3 + (γ i * γ i) * Complex.I_mul_I
  let s₀ (i : Fin r) : ℂ := -Complex.I * γ i
  have hs₀ (i) : s₀ i = Complex.I ∨ s₀ i = -Complex.I := by
    have h : (γ i - 1) * (γ i + 1) = 0 := by linear_combination hγsq i
    rcases mul_eq_zero.mp h with h | h
    · right; simp only [s₀]; rw [sub_eq_zero.mp h]; ring
    · left; simp only [s₀]; rw [eq_neg_of_add_eq_zero_left h]; ring
  -- flipping any set of signs
  have flip : ∀ S : Finset (Fin r), ∃ v : V, v ≠ 0 ∧
      ∀ i, J i v = (if i ∈ S then -s₀ i else s₀ i) • v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨v₀, hv₀, fun i => by rw [if_neg (Finset.notMem_empty i)]; exact hγ' i⟩
    | insert a S ha ih =>
      obtain ⟨v, hv, hJ⟩ := ih
      refine ⟨g a v, fun h0 => hv ?_, fun i => ?_⟩
      · have := hg a v
        rw [h0, map_zero] at this
        exact neg_eq_zero.mp this.symm
      · by_cases hia : i = a
        · subst hia
          rw [hanti, hJ, if_neg ha, if_pos (Finset.mem_insert_self _ _), map_smul, neg_smul]
        · rw [hpass a i hia, hJ, map_smul]
          congr 1
          simp [Finset.mem_insert, hia]
  let S : Finset (Fin r) := Finset.univ.filter fun i => ¬ s₀ i = (if σ i then Complex.I else -Complex.I)
  obtain ⟨v, hv, hJ⟩ := flip S
  refine ⟨v, hv, fun i => ?_⟩
  rw [hJ]
  congr 1
  by_cases hi : s₀ i = (if σ i then Complex.I else -Complex.I)
  · rw [if_neg (by simp [S, hi])]; exact hi
  · rw [if_pos (by simp [S, hi])]
    rcases hs₀ i with h | h <;> cases hσ : σ i <;> simp [h, hσ] at hi ⊢

end Signs

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {br : L →ₗ[ℝ] L →ₗ[ℝ] L} {k t p : Submodule ℝ L}
  (e : OrthonormalBasis ι ℝ p) (c : ι → V →L[ℂ] V)

/-- Matrix coefficients of ad z on 𝔭. -/
def coef (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (e : OrthonormalBasis ι ℝ p) (z : L) (i j : ι) : ℝ :=
  ⟪br z (e i), (e j : L)⟫_ℝ

/-- The quadratic Clifford lift ¼ ∑ ⟨[z,eᵢ],eⱼ⟩ cᵢcⱼ. -/
def spinRep (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (e : OrthonormalBasis ι ℝ p) (c : ι → V →L[ℂ] V) :
    L →ₗ[ℝ] (V →L[ℂ] V) where
  toFun z := (4 : ℂ)⁻¹ • ∑ i, ∑ j, (coef br e z i j : ℂ) • (c i * c j)
  map_add' z z' := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coef, map_add, LinearMap.add_apply, inner_add_left, Complex.ofReal_add, add_smul]
  map_smul' r z := by
    simp only [coef, map_smul, LinearMap.smul_apply, inner_smul_left, conj_trivial,
      Complex.ofReal_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    ring

theorem spinRep_apply (z : L) :
    spinRep br e c z = (4 : ℂ)⁻¹ • ∑ i, ∑ j, (coef br e z i j : ℂ) • (c i * c j) := rfl

variable (d : ToralData br k t)
include d

theorem coef_skew (z : L) (i j : ι) : coef br e z i j = -coef br e z j i := by
  unfold coef
  rw [d.adSkew, real_inner_comm]

variable {c} (hc : IsClifford c)
include hc

omit d in
theorem clifford_triple (i j m : ι) : c i * c j * c m - c m * (c i * c j) =
    (if j = m then -(2 : ℂ) • c i else 0) - (if i = m then -(2 : ℂ) • c j else 0) := by
  have h1 : c i * c j * c m - c m * (c i * c j) =
      c i * (c j * c m + c m * c j) - (c i * c m + c m * c i) * c j := by noncomm_ring
  rw [h1, hc.anti, hc.anti]
  split_ifs <;> simp

/-- The lift acts on the generators by the adjoint action. -/
theorem spinRep_comm (z : L) (m : ι) :
    spinRep br e c z * c m - c m * spinRep br e c z = ∑ j, (coef br e z m j : ℂ) • c j := by
  rw [spinRep_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have h1 (i : ι) : (∑ j, (coef br e z i j : ℂ) • (c i * c j)) * c m -
      c m * ∑ j, (coef br e z i j : ℂ) • (c i * c j) =
      -(2 : ℂ) • ((coef br e z i m : ℂ) • c i) +
        (if i = m then (2 : ℂ) • ∑ j, (coef br e z i j : ℂ) • c j else 0) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, clifford_triple hc, smul_sub, smul_ite,
      smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    by_cases h : i = m
    · simp only [h, ite_true, Finset.sum_const_zero, Finset.smul_sum, smul_smul]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · rw [mul_comm]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← neg_smul]; congr 1; ring
    · simp only [h, ite_false, Finset.sum_const_zero, sub_zero, add_zero, smul_smul]
      rw [mul_comm]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∑ i, -(2 : ℂ) • ((coef br e z i m : ℂ) • c i) = (2 : ℂ) • ∑ j, (coef br e z m j : ℂ) • c j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coef_skew e d z i m, smul_smul, smul_smul]
    congr 1; push_cast; ring
  rw [h2, ← add_smul, smul_smul]
  norm_num

omit d hc in
theorem expand (x : L) (hx : x ∈ p) : x = ∑ m, ⟪x, (e m : L)⟫_ℝ • (e m : L) := by
  have h := congrArg Subtype.val (e.sum_repr' ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  exact h.symm.trans (Finset.sum_congr rfl fun m _ => by rw [real_inner_comm]; rfl)

theorem spinRep_skew (z : L) (v w : V) :
    ⟪spinRep br e c z v, w⟫_ℂ = -⟪v, spinRep br e c z w⟫_ℂ := by
  have h1 (i j : ι) : ⟪(c i * c j) v, w⟫_ℂ = ⟪v, (c j * c i) w⟫_ℂ := by
    change ⟪c i (c j v), w⟫_ℂ = ⟪v, c j (c i w)⟫_ℂ
    rw [hc.skew, hc.skew, neg_neg]
  simp only [spinRep_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, inner_smul_left, inner_smul_right, sum_inner,
    inner_sum, h1]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  have h4 : (starRingEnd ℂ) (4 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by
    rw [map_inv₀]; congr 1; exact Complex.conj_ofReal 4
  rw [h4]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coef_skew e d z j i, Complex.conj_ofReal]
  push_cast
  ring

variable (hkp : ∀ z ∈ k, ∀ x ∈ p, br z x ∈ p)
include hkp

omit hc in
theorem coef_bracket (z z' : L) (hz : z ∈ k) (hz' : z' ∈ k) (i j : ι) :
    coef br e (br z z') i j =
      ∑ m, (coef br e z' i m * coef br e z m j - coef br e z i m * coef br e z' m j) := by
  have hj : br (br z z') (e i) = br z (br z' (e i)) - br z' (br z (e i)) := by
    rw [d.jacobi z z' (e i)]; abel
  have e1 : br z (br z' (e i)) = ∑ m, coef br e z' i m • br z (e m) := by
    nth_rewrite 1 [expand e (br z' (e i)) (hkp z' hz' _ (e i).prop)]
    simp only [map_sum, map_smul, coef]
  have e2 : br z' (br z (e i)) = ∑ m, coef br e z i m • br z' (e m) := by
    nth_rewrite 1 [expand e (br z (e i)) (hkp z hz _ (e i).prop)]
    simp only [map_sum, map_smul, coef]
  unfold coef at *
  rw [hj, e1, e2, inner_sub_left, sum_inner, sum_inner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_smul_left, inner_smul_left]
  rfl

/-- The lift is a Lie algebra homomorphism on 𝔨. -/
theorem spinRep_bracket (z z' : L) (hz : z ∈ k) (hz' : z' ∈ k) :
    spinRep br e c (br z z') =
      spinRep br e c z * spinRep br e c z' - spinRep br e c z' * spinRep br e c z := by
  set Rz := spinRep br e c z with hRz
  have hcomm (i j : ι) : Rz * (c i * c j) - (c i * c j) * Rz =
      (∑ l, (coef br e z i l : ℂ) • (c l * c j)) + ∑ l, (coef br e z j l : ℂ) • (c i * c l) := by
    have h1 : Rz * (c i * c j) - (c i * c j) * Rz =
        (Rz * c i - c i * Rz) * c j + c i * (Rz * c j - c j * Rz) := by noncomm_ring
    rw [h1, hRz, spinRep_comm e d hc, spinRep_comm e d hc, Finset.sum_mul, Finset.mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm]
  have hL : Rz * spinRep br e c z' - spinRep br e c z' * Rz =
      (4 : ℂ)⁻¹ • ∑ i, ∑ j, (coef br e z' i j : ℂ) • (Rz * (c i * c j) - (c i * c j) * Rz) := by
    rw [spinRep_apply e c z']
    simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, smul_sub,
      Finset.sum_sub_distrib]
  rw [hL, spinRep_apply]
  congr 1
  simp_rw [hcomm, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  have t1 : ∑ i, ∑ j, ∑ l, ((coef br e z' i j : ℂ) * (coef br e z i l : ℂ)) • (c l * c j) =
      ∑ i, ∑ j, (∑ m, -((coef br e z i m : ℂ) * (coef br e z' m j : ℂ))) • (c i * c j) := by
    calc ∑ i, ∑ j, ∑ l, ((coef br e z' i j : ℂ) * (coef br e z i l : ℂ)) • (c l * c j)
        = ∑ j, ∑ i, ∑ l, ((coef br e z' i j : ℂ) * (coef br e z i l : ℂ)) • (c l * c j) :=
          Finset.sum_comm
      _ = ∑ j, ∑ l, ∑ i, ((coef br e z' i j : ℂ) * (coef br e z i l : ℂ)) • (c l * c j) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ l, ∑ j, ∑ i, ((coef br e z' i j : ℂ) * (coef br e z i l : ℂ)) • (c l * c j) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [coef_skew e d z m i]
          congr 1; push_cast; ring
  have t2 : ∑ i, ∑ j, ∑ l, ((coef br e z' i j : ℂ) * (coef br e z j l : ℂ)) • (c i * c l) =
      ∑ i, ∑ j, (∑ m, (coef br e z' i m : ℂ) * (coef br e z m j : ℂ)) • (c i * c j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_smul]
  rw [t1, t2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_smul, coef_bracket e d hkp z z' hz hz' i j]
  congr 1
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

omit d hc hkp in
theorem expand' {κ : Type*} [Fintype κ] {q : Submodule ℝ L} (b : OrthonormalBasis κ ℝ q) (x : L)
    (hx : x ∈ q) : x = ∑ m, ⟪x, (b m : L)⟫_ℝ • (b m : L) := by
  have h := congrArg Subtype.val (b.sum_repr' ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  exact h.symm.trans (Finset.sum_congr rfl fun m _ => by rw [real_inner_comm]; rfl)

variable (hpp : ∀ x ∈ p, ∀ y ∈ p, br x y ∈ k)
include hpp

/-- The Casimir of the Clifford lift is the scalar ⅛ ∑ ‖[eᵢ,eⱼ]‖². -/
theorem spin_casimir {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ k) :
    casimir (spinRep br e c) b =
      (((8 : ℝ)⁻¹ * ∑ i, ∑ j, ‖br (e i) (e j)‖ ^ 2 : ℝ) : ℂ) • (1 : V →L[ℂ] V) := by
  set R := spinRep br e c with hR
  let w (i j : ι) : L := br (e i) (e j)
  have hw (i j : ι) : w i j ∈ k := hpp _ (e i).prop _ (e j).prop
  let T (i j m : ι) : V →L[ℂ] V := ∑ l, (coef br e (w i j) m l : ℂ) • c l
  let M (i j m : ι) : V →L[ℂ] V := c m * c i * c j
  -- Step 1: contract the basis of 𝔨.
  have step1 : ∑ a, R (b a) * R (b a) = (4 : ℂ)⁻¹ • ∑ i, ∑ j, R (w i j) * (c i * c j) := by
    have h1 (a : κ) : R (b a) * R (b a) =
        (4 : ℂ)⁻¹ • ∑ i, ∑ j, (coef br e (b a) i j : ℂ) • (R (b a) * (c i * c j)) := by
      nth_rewrite 2 [hR]
      rw [spinRep_apply, mul_smul_comm, Finset.mul_sum]
      simp only [Finset.mul_sum, mul_smul_comm]
    simp_rw [h1, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : R (w i j) = ∑ a, (coef br e (b a) i j : ℂ) • R (b a) := by
      nth_rewrite 1 [expand' b (w i j) (hw i j)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, ← Complex.coe_smul]
      congr 2
      change ⟪br (e i) (e j), (b a : L)⟫_ℝ = ⟪br (b a) (e i), (e j : L)⟫_ℝ
      rw [d.inv (b a) (e i) (e j)]
      exact real_inner_comm _ _
    rw [h2, Finset.sum_mul]
    simp only [smul_mul_assoc]
  -- Step 2: the lift of a bracket with the generators on the right.
  have step2 (i j : ι) : R (w i j) = -(4 : ℂ)⁻¹ • ∑ m, T i j m * c m := by
    rw [hR, spinRep_apply, neg_smul, ← smul_neg]
    congr 1
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coef_skew e d (w i j) l m, smul_mul_assoc]
    push_cast
    rw [neg_smul]
  have Tanti (i j m : ι) : T i j m = -T j i m := by
    change ∑ l, _ = -∑ l, _
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : coef br e (w i j) m l = -coef br e (w j i) m l := by
      change ⟪br (br (e i) (e j)) (e m), (e l : L)⟫_ℝ = -⟪br (br (e j) (e i)) (e m), (e l : L)⟫_ℝ
      rw [d.skew (e i) (e j)]
      simp
    rw [this]; push_cast; rw [neg_smul]
  have Tdiag (j m : ι) : T j j m = 0 := by
    have := Tanti j j m
    have h2 : (2 : ℂ) • T j j m = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have Tcyc (i j m : ι) : T i j m + T j m i + T m i j = 0 := by
    change ∑ l, _ + ∑ l, _ + ∑ l, _ = 0
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← add_smul, ← add_smul]
    have : coef br e (w i j) m l + coef br e (w j m) i l + coef br e (w m i) j l = 0 := by
      change ⟪br (br (e i) (e j)) (e m), (e l : L)⟫_ℝ + ⟪br (br (e j) (e m)) (e i), (e l : L)⟫_ℝ +
        ⟪br (br (e m) (e i)) (e j), (e l : L)⟫_ℝ = 0
      rw [← inner_add_left, ← inner_add_left]
      have hj : br (br (e i) (e j)) (e m) + br (br (e j) (e m)) (e i) + br (br (e m) (e i)) (e j) = (0 : L) := by
        have j1 := d.jacobi (e i) (e j) (e m)
        have s1 : br (br (e j) (e m)) (e i) = -br (e i) (br (e j) (e m)) := d.skew _ _
        have s2 : br (br (e m) (e i)) (e j) = br (e j) (br (e i) (e m)) := by
          rw [d.skew (e m) (e i), map_neg, LinearMap.neg_apply, d.skew (br _ _) (e j)]
          simp
        rw [s1, s2, j1]; abel
      rw [hj, inner_zero_left]
    rw [show ((coef br e (w i j) m l : ℂ) + (coef br e (w j m) i l : ℂ) + (coef br e (w m i) j l : ℂ)) =
      ((coef br e (w i j) m l + coef br e (w j m) i l + coef br e (w m i) j l : ℝ) : ℂ) by push_cast; ring,
      this]
    simp
  have MA (i j m : ι) : M j m i = M i j m +
      ((if j = m then -(2 : ℂ) • c i else 0) - (if i = m then -(2 : ℂ) • c j else 0)) := by
    have := clifford_triple hc i j m
    change c i * c j * c m = c m * c i * c j + _
    rw [← this]; noncomm_ring
  have MB (i j m : ι) : M m i j = M i j m +
      ((if j = m then -(2 : ℂ) • c i else 0) - (if j = i then -(2 : ℂ) • c m else 0)) := by
    have h1 := clifford_triple hc i j m
    have h2 := clifford_triple hc j m i
    change c j * c m * c i = c m * c i * c j + _
    have e1 : c j * c m * c i = c m * c i * c j + (c i * c j * c m - c m * (c i * c j)) +
        (c j * c m * c i - c i * (c j * c m)) := by noncomm_ring
    rw [e1, h1, h2]
    by_cases hmi : m = i
    · subst hmi; simp; abel
    · have hmi' : ¬ i = m := fun h => hmi h.symm
      simp [hmi, hmi']; abel
  let Sg : V →L[ℂ] V := ∑ i, ∑ j, T i j j * c i
  let S : V →L[ℂ] V := ∑ i, ∑ j, ∑ m, T i j m * M i j m
  have re1 : S = ∑ i, ∑ j, ∑ m, T j m i * M j m i :=
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm)).symm
  have re2 : S = ∑ i, ∑ j, ∑ m, T m i j * M m i j :=
    ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm).symm
  have s1 : ∑ i, ∑ j, ∑ m, T j m i * (if j = m then -(2 : ℂ) • c i else 0) = 0 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Tdiag, zero_mul,
      Finset.sum_const_zero]
  have s2 : ∑ i, ∑ j, ∑ m, T j m i * (if i = m then -(2 : ℂ) • c j else 0) = -(2 : ℂ) • Sg := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_smul_comm]
    rw [Finset.sum_comm]
    simp only [Sg, Finset.smul_sum]
  have s3 : ∑ i, ∑ j, ∑ m, T m i j * (if j = m then -(2 : ℂ) • c i else 0) = (2 : ℂ) • Sg := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_smul_comm]
    simp only [Sg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Tanti j i j, neg_mul, smul_neg, neg_smul, neg_neg]
  have s4 : ∑ i, ∑ j, ∑ m, T m i j * (if j = i then -(2 : ℂ) • c m else 0) = -(2 : ℂ) • Sg := by
    have h1 (i : ι) : ∑ j, ∑ m, T m i j * (if j = i then -(2 : ℂ) • c m else 0) =
        ∑ m, T m i i * (-(2 : ℂ) • c m) := by
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [h1, mul_smul_comm]
    rw [Finset.sum_comm]
    simp only [Sg, Finset.smul_sum]
  have hS3 : S + S + S = (6 : ℂ) • Sg := by
    nth_rewrite 2 [re1]
    nth_rewrite 2 [re2]
    change (∑ i, ∑ j, ∑ m, T i j m * M i j m) + _ + _ = _
    simp only [← Finset.sum_add_distrib]
    have term (i j m : ι) : T i j m * M i j m + T j m i * M j m i + T m i j * M m i j =
        T j m i * (if j = m then -(2 : ℂ) • c i else 0) -
          T j m i * (if i = m then -(2 : ℂ) • c j else 0) +
        (T m i j * (if j = m then -(2 : ℂ) • c i else 0) -
          T m i j * (if j = i then -(2 : ℂ) • c m else 0)) := by
      rw [MA i j m, MB i j m]
      have h0 : (T i j m + T j m i + T m i j) * M i j m = 0 := by rw [Tcyc i j m, zero_mul]
      have h1 : T i j m * M i j m +
          T j m i * (M i j m + ((if j = m then -(2 : ℂ) • c i else 0) - (if i = m then -(2 : ℂ) • c j else 0))) +
          T m i j * (M i j m + ((if j = m then -(2 : ℂ) • c i else 0) - (if j = i then -(2 : ℂ) • c m else 0))) =
          (T i j m + T j m i + T m i j) * M i j m +
          (T j m i * (if j = m then -(2 : ℂ) • c i else 0) -
            T j m i * (if i = m then -(2 : ℂ) • c j else 0) +
          (T m i j * (if j = m then -(2 : ℂ) • c i else 0) -
            T m i j * (if j = i then -(2 : ℂ) • c m else 0))) := by
        simp only [mul_add, mul_sub, add_mul]
        abel
      rw [h1, h0, zero_add]
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, s1, s2, s3, s4]
    module
  have hS : S = (2 : ℂ) • Sg := by
    have h3 : (3 : ℂ) • S = (3 : ℂ) • ((2 : ℂ) • Sg) := by
      rw [smul_smul]; norm_num
      rw [← hS3]; module
    exact smul_right_injective _ (by norm_num : (3 : ℂ) ≠ 0) h3
  -- Step 3: evaluate the remaining quadratic expression.
  let q (i l : ι) : ℝ := ∑ j, coef br e (w i j) j l
  have hq (i l : ι) : q i l = -∑ j, ⟪br (e i) (e j), br (e l) (e j)⟫_ℝ := by
    change ∑ j, ⟪br (br (e i) (e j)) (e j), (e l : L)⟫_ℝ = _
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [d.inv, d.skew (e j) (e l), inner_neg_right]
  have qsymm (i l : ι) : q i l = q l i := by
    rw [hq, hq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => real_inner_comm _ _
  have hSg : Sg = ∑ i, ∑ l, (q i l : ℂ) • (c l * c i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ j, (∑ l, (coef br e (w i j) j l : ℂ) • c l) * c i = _
    simp_rw [Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    exact (Complex.ofReal_sum _ _).symm
  have hSg2 : Sg + Sg = -(2 : ℂ) • ((∑ i, q i i : ℝ) : ℂ) • (1 : V →L[ℂ] V) := by
    have hSg' : Sg = ∑ i, ∑ l, (q l i : ℂ) • (c i * c l) := hSg.trans Finset.sum_comm
    rw [show Sg + Sg = (∑ i, ∑ l, (q i l : ℂ) • (c l * c i)) + ∑ i, ∑ l, (q l i : ℂ) • (c i * c l) from
      congrArg₂ (· + ·) hSg hSg']
    simp only [← Finset.sum_add_distrib]
    have t (i l : ι) : (q i l : ℂ) • (c l * c i) + (q l i : ℂ) • (c i * c l) =
        if i = l then -(2 : ℂ) • (q i i : ℂ) • (1 : V →L[ℂ] V) else 0 := by
      rw [qsymm l i, ← smul_add, add_comm, hc.anti i l]
      split_ifs with h
      · subst h; rw [smul_comm]
      · rw [smul_zero]
    simp only [t, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.smul_sum, ← Finset.sum_smul]
    push_cast
    rfl
  have hqq : ∑ i, q i i = -∑ i, ∑ j, ‖br (e i) (e j)‖ ^ 2 := by
    simp_rw [hq, Finset.sum_neg_distrib, real_inner_self_eq_norm_sq]
  have hSgf : Sg = ((∑ i, ∑ j, ‖br (e i) (e j)‖ ^ 2 : ℝ) : ℂ) • (1 : V →L[ℂ] V) := by
    have h2 : (2 : ℂ) • Sg = (2 : ℂ) • (((∑ i, ∑ j, ‖br (e i) (e j)‖ ^ 2 : ℝ) : ℂ) • (1 : V →L[ℂ] V)) := by
      rw [two_smul, hSg2, hqq]
      push_cast
      try module
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2
  unfold casimir
  rw [step1]
  have step3 : ∑ i, ∑ j, R (w i j) * (c i * c j) = -(4 : ℂ)⁻¹ • S := by
    simp only [step2, smul_mul_assoc, Finset.sum_mul, ← Finset.smul_sum]
    congr 1
  rw [step3, hS, hSgf, smul_smul, smul_smul, smul_smul, ← neg_smul]
  congr 1
  push_cast
  ring

section Weights
omit d hkp hpp

omit hc in
theorem sum_coef_of_bracket (z : L) (a a' : ι) (lam : ℝ) (h : br z (e a) = lam • (e a' : L)) :
    ∑ j, (coef br e z a j : ℂ) • (c a * c j) = (lam : ℂ) • (c a * c a') := by
  have h1 (j : ι) : coef br e z a j = if a' = j then lam else 0 := by
    unfold coef
    rw [h, inner_smul_left]
    have := orthonormal_iff_ite.mp e.orthonormal a' j
    change ⟪(e a' : L), (e j : L)⟫_ℝ = _ at this
    rw [this]
    split_ifs <;> simp
  simp_rw [h1]
  simp [Finset.sum_ite_eq]

theorem anti_apply (a b : ι) (hab : a ≠ b) (v : V) : c a (c b v) = -c b (c a v) := by
  have := DFunLike.congr_fun (hc.anti a b) v
  rw [if_neg hab] at this
  exact eq_neg_of_add_eq_zero_left this

theorem sq_apply (a : ι) (v : V) : c a (c a v) = -v := by
  have := DFunLike.congr_fun (hc.anti a a) v
  rw [if_pos rfl] at this
  change c a (c a v) + c a (c a v) = -(2 : ℂ) • v at this
  have h2 : (2 : ℂ) • c a (c a v) = (2 : ℂ) • -v := by rw [two_smul, this]; module
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

variable {r q : ℕ} (e' : OrthonormalBasis ((Fin r × Bool) ⊕ Fin q) ℝ p)
  {c' : (Fin r × Bool) ⊕ Fin q → V →L[ℂ] V} (hc' : IsClifford c')
  (θ : Fin r → Module.Dual ℝ t)
  (hrot : ∀ i, Pair br t (θ i) (e' (.inl (i, false))) (e' (.inl (i, true))))
  (hfix : ∀ (u : t) (j : Fin q), br u (e' (.inr j)) = 0)

omit hc in
include hc' hrot hfix in
/-- On the torus the lift is half the sum of the plane rotations. -/
theorem spinRep_torus (u : t) : spinRep br e' c' u =
    (2 : ℂ)⁻¹ • ∑ i, (θ i u : ℂ) • (c' (.inl (i, false)) * c' (.inl (i, true))) := by
  rw [spinRep_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have h0 (i : Fin r) := sum_coef_of_bracket e' (c := c') u (.inl (i, false)) (.inl (i, true)) (θ i u) (hrot i u).1
  have h1 (i : Fin r) := sum_coef_of_bracket e' (c := c') u (.inl (i, true)) (.inl (i, false)) (-(θ i u)) (hrot i u).2
  have h2 (j : Fin q) := sum_coef_of_bracket e' (c := c') u (.inr j) (.inr j) 0
    ((hfix u j).trans (zero_smul ℝ _).symm)
  have hsw (i : Fin r) : c' (.inl (i, true)) * c' (.inl (i, false)) =
      -(c' (.inl (i, false)) * c' (.inl (i, true))) := by
    have := hc'.anti (.inl (i, true)) (.inl (i, false))
    rw [if_neg (by simp)] at this
    exact eq_neg_of_add_eq_zero_left this
  simp only [h0, h1, h2, hsw, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero,
    Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]
  simp_rw [← two_smul ℂ]
  rw [← Finset.smul_sum, smul_smul]
  norm_num

omit hc in
include hc' hrot hfix in
/-- Every signed half-sum of the rotation speeds is a weight of the lift. -/
theorem exists_spin_weight [Nontrivial V] (ε : Fin r → Bool) : ∃ v : V, v ≠ 0 ∧ ∀ u : t,
    spinRep br e' c' u v =
      (Complex.I * ((((2 : ℝ)⁻¹ • ∑ i, if ε i then θ i else -θ i : Module.Dual ℝ t) u : ℝ) : ℂ)) • v := by
  let J (i : Fin r) : V →L[ℂ] V := c' (.inl (i, false)) * c' (.inl (i, true))
  let g (i : Fin r) : V →L[ℂ] V := c' (.inl (i, false))
  have ne01 (i : Fin r) : (Sum.inl (i, false) : (Fin r × Bool) ⊕ Fin q) ≠ Sum.inl (i, true) := by simp
  have neij (i j : Fin r) (h : j ≠ i) (b b' : Bool) :
      (Sum.inl (j, b) : (Fin r × Bool) ⊕ Fin q) ≠ Sum.inl (i, b') := by simp [h]
  obtain ⟨v, hv, hJ⟩ := exists_sign_vector J g
    (fun i v w => by
      change ⟪c' _ (c' _ v), w⟫_ℂ = -⟪v, c' _ (c' _ w)⟫_ℂ
      rw [hc'.skew, hc'.skew, neg_neg, anti_apply hc' _ _ (ne01 i).symm, inner_neg_right])
    (fun i v => by
      change c' (.inl (i, false)) (c' (.inl (i, true)) (c' (.inl (i, false)) (c' (.inl (i, true)) v))) = -v
      rw [anti_apply hc' (.inl (i, true)) (.inl (i, false)) (ne01 i).symm, sq_apply hc', map_neg,
        map_neg, map_neg, neg_neg, sq_apply hc'])
    (fun i j v => by
      by_cases h : j = i
      · subst h; rfl
      · have n1 := (neij i j h false true).symm
        have n2 := (neij i j h false false).symm
        have n3 := (neij i j h true true).symm
        have n4 := (neij i j h true false).symm
        calc c' (.inl (i, false)) (c' (.inl (i, true)) (c' (.inl (j, false)) (c' (.inl (j, true)) v)))
            = c' (.inl (i, false)) (-(c' (.inl (j, false)) (c' (.inl (i, true)) (c' (.inl (j, true)) v)))) := by
              rw [anti_apply hc' (.inl (i, true)) (.inl (j, false)) n1]
          _ = c' (.inl (j, false)) (c' (.inl (i, false)) (c' (.inl (i, true)) (c' (.inl (j, true)) v))) := by
              rw [map_neg, anti_apply hc' (.inl (i, false)) (.inl (j, false)) n2, neg_neg]
          _ = c' (.inl (j, false)) (c' (.inl (i, false)) (-(c' (.inl (j, true)) (c' (.inl (i, true)) v)))) := by
              rw [anti_apply hc' (.inl (i, true)) (.inl (j, true)) n3]
          _ = c' (.inl (j, false)) (c' (.inl (j, true)) (c' (.inl (i, false)) (c' (.inl (i, true)) v))) := by
              rw [map_neg, anti_apply hc' (.inl (i, false)) (.inl (j, true)) n4, neg_neg])
    (fun i v => sq_apply hc' _ v)
    (fun i v => by
      change c' _ (c' _ (c' _ v)) = -c' _ (c' _ (c' _ v))
      rw [anti_apply hc' _ _ (ne01 i).symm, map_neg])
    (fun i j h v => by
      calc c' (.inl (j, false)) (c' (.inl (j, true)) (c' (.inl (i, false)) v))
          = c' (.inl (j, false)) (-(c' (.inl (i, false)) (c' (.inl (j, true)) v))) := by
            rw [anti_apply hc' (.inl (j, true)) (.inl (i, false)) (neij i j h true false)]
        _ = c' (.inl (i, false)) (c' (.inl (j, false)) (c' (.inl (j, true)) v)) := by
            rw [map_neg, anti_apply hc' (.inl (j, false)) (.inl (i, false)) (neij i j h false false), neg_neg])
    ε
  refine ⟨v, hv, fun u => ?_⟩
  rw [spinRep_torus e' hc' θ hrot hfix u]
  have hJ' (i : Fin r) : (c' (.inl (i, false)) * c' (.inl (i, true))) v =
      (if ε i then Complex.I else -Complex.I) • v := hJ i
  simp only [smul_apply, sum_apply, hJ', smul_smul, ← Finset.sum_smul, LinearMap.smul_apply,
    LinearMap.coe_sum, Finset.sum_apply, smul_eq_mul]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ε i <;> simp <;> ring

omit hc in
include hrot hfix in
/-- The spin-weight Casimir estimate: ⟨μ, μ + 2ρ⟩ ≤ ⅛ ∑ ‖[eᵢ,eⱼ]‖² for every signed
half-sum μ of the rotation speeds on 𝔭. -/
theorem spin_weight_le (d : ToralData br k t) (hkp : ∀ z ∈ k, ∀ x ∈ p, br z x ∈ p)
    (hpp : ∀ x ∈ p, ∀ y ∈ p, br x y ∈ k) (u₀ : t)
    (hreg : ∀ α ∈ roots br k t, α u₀ ≠ 0) (Φ : Finset (Module.Dual ℝ t))
    (hΦ : ∀ α, α ∈ Φ ↔ α ∈ roots br k t ∧ 0 < α u₀)
    (s : Module.Dual ℝ t → t) (hs : ∀ μ (u : t), ⟪(s μ : L), (u : L)⟫_ℝ = μ u)
    (ε : Fin r → Bool) (μ : Module.Dual ℝ t)
    (hμ : μ = (2 : ℝ)⁻¹ • ∑ i, if ε i then θ i else -θ i) :
    μ (s μ) + ∑ α ∈ Φ, α (s μ) ≤ (8 : ℝ)⁻¹ * ∑ i, ∑ j, ‖br (e' i) (e' j)‖ ^ 2 := by
  classical
  obtain ⟨W, _, _, _, cW, hW, hcW⟩ := exists_clifford ((Fin r × Bool) ⊕ Fin q)
  obtain ⟨v, hv, hw⟩ := exists_spin_weight e' hcW θ hrot hfix ε
  rw [← hμ] at hw
  let R := spinRep br e' cW
  let b := stdOrthonormalBasis ℝ k
  have h1 := weight_le_casimir R d
    (fun x hx y hy => spinRep_bracket e' d hcW hkp x y hx hy)
    (fun x _ v w => spinRep_skew e' d hcW x v w) b u₀ hreg Φ hΦ s hs μ v hw
  rw [spin_casimir e' d hcW hkp hpp b] at h1
  have hv2 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.mpr hv; positivity
  have h2 : RCLike.re ⟪(((8 : ℝ)⁻¹ * ∑ i, ∑ j, ‖br (e' i) (e' j)‖ ^ 2 : ℝ) : ℂ) • v, v⟫_ℂ =
      ((8 : ℝ)⁻¹ * ∑ i, ∑ j, ‖br (e' i) (e' j)‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  change _ ≤ RCLike.re ⟪(((8 : ℝ)⁻¹ * ∑ i, ∑ j, ‖br (e' i) (e' j)‖ ^ 2 : ℝ) : ℂ) • v, v⟫_ℂ at h1
  rw [h2] at h1
  exact le_of_mul_le_mul_right h1 hv2

end Weights

end CartanDetection.SpinCasimir
