module
public import CartanDetection.Lib.CoverUnitarize
public import CartanDetection.Lib.RhoIntegrality
public import CartanDetection.Lib.CoverIntegration
public import CartanDetection.Lib.CoverPeriods
public import CartanDetection.Lib.ConstructionLemmasB
public import CartanDetection.Lib.WeylNumerators

/-! Period conditions for abstract highest weight modules of the spin isotropy cover. -/
@[expose] public section
noncomputable section
namespace CartanDetection
namespace CoverModulePeriods
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {X : SymmetricSpace} {P : Presentation X}

set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite P).toFinset

/-- The weights `(ν₀ - ρ_K) - ∑ n_α α` are `-½∑θ` modulo `2π` on the periods. -/
theorem weight_period {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (ν₀ : Weight P)
    (hν₀ : ∀ u : torusLie P, mulInvariantExp (I := model P.group.E) (G := P.group.G)
      (u : P.group.E) = 1 → ∃ m : ℤ, ν₀ u = 2 * Real.pi * m)
    (n : Φ → ℕ) (u : torusLie P)
    (hu : mulInvariantExp (I := model P.group.E) (G := P.group.G) (u : P.group.E) = 1) :
    ∃ m : ℤ, ((ν₀ - rhoK P) - ∑ α, n α • (α : Weight P)) u =
      -((1 / 2) * ∑ i, θ i u) + 2 * Real.pi * m := by
  obtain ⟨m₀, hm₀⟩ := hν₀ u hu
  obtain ⟨m₁, hm₁⟩ := rhoK_period hθ u hu
  choose a ha using fun α : Φ => RhoIntegrality.rootK_period α u hu
  refine ⟨m₀ - m₁ - ∑ α, (n α : ℤ) * a α, ?_⟩
  have hs : (∑ α, n α • (α : Weight P)) u = ∑ α : Φ, (n α : ℝ) * (2 * Real.pi * a α) := by
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun α _ => by rw [LinearMap.smul_apply, nsmul_eq_mul, ha]
  have hs' : ∑ α : Φ, (n α : ℝ) * (2 * Real.pi * a α) =
      2 * Real.pi * ∑ α : Φ, (n α : ℝ) * a α := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hs, hs']
  push_cast
  linear_combination hm₀ - hm₁

/-- `exp (i(-s + 2πm)) = cos s` when `cos s = ±1`. -/
theorem cexp_shift (s : ℝ) (hs : Real.cos s = 1 ∨ Real.cos s = -1) (m : ℤ) :
    Complex.exp (Complex.I * ((-s + 2 * Real.pi * m : ℝ) : ℂ)) = (Real.cos s : ℂ) := by
  have hsin : Real.sin s = 0 := by
    have h3 := Real.sin_sq_add_cos_sq s
    have h4 : Real.cos s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have hx : -s + 2 * Real.pi * m = -s + m * (2 * Real.pi) := by ring
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hx,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg, hsin]
  simp

section Matrix
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem toMatrix_eq_diagonal (v : Module.Basis ι ℂ V) (f : Module.End ℂ V) (c : ι → ℂ)
    (hf : ∀ i, f (v i) = c i • v i) : LinearMap.toMatrix v v f = Matrix.diagonal c := by
  ext i j
  rw [LinearMap.toMatrix_apply, hf, map_smul, v.repr_self, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem exp_toMatrix_eq_diagonal (v : Module.Basis ι ℂ V) (f : Module.End ℂ V) (c : ι → ℂ)
    (hf : ∀ i, f (v i) = c i • v i) :
    NormedSpace.exp (LinearMap.toMatrix v v f) = Matrix.diagonal fun i => Complex.exp (c i) := by
  rw [toMatrix_eq_diagonal v f c hf, Matrix.exp_diagonal, Complex.exp_eq_exp_ℂ]
  congr 1
  funext i
  exact Pi.coe_exp c i

end Matrix

section Torus
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An element of `K̂` whose exponential is `1` or `z` lies over a period of `exp_G`. -/
theorem exp_G_eq_one (w : (spinCover P).H.E)
    (h : mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w = 1 ∨
      mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w =
        (spinCover P).z) :
    mulInvariantExp (I := model P.group.E) (G := P.group.G) (coverD P w) = 1 := by
  rw [← cover_q_exp]
  exact (cover_ker P _).mpr h

/-- **Torus case, abstract form.** If `d w` acts diagonally in the basis `v` with eigenvalues
`i ν_i`, where each `ν_i ≡ -½∑θ` modulo `2π` on periods, then `exp (d w)` is `1` or `-1`
according as `exp w` is `1` or `z`. -/
theorem torus_exp_of_period {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (v : Module.Basis ι ℂ V)
    (d : (spinCover P).H.E →ₗ[ℝ] Module.End ℂ V) (ν : ι → Weight P)
    (hv : ∀ i w (hw : coverD P w ∈ torusLie P),
      d w (v i) = (Complex.I * (ν i ⟨coverD P w, hw⟩ : ℂ)) • v i)
    (hper : ∀ i (u : torusLie P), mulInvariantExp (I := model P.group.E) (G := P.group.G)
      (u : P.group.E) = 1 → ∃ m : ℤ, ν i u = -((1 / 2) * ∑ j, θ j u) + 2 * Real.pi * m)
    (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P) :
    (mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w = 1 →
      NormedSpace.exp (LinearMap.toMatrix v v (d w)) = 1) ∧
    (mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w =
        (spinCover P).z → NormedSpace.exp (LinearMap.toMatrix v v (d w)) = -1) := by
  set u : torusLie P := ⟨coverD P w, hw⟩
  set s : ℝ := (1 / 2) * ∑ j, θ j u
  have hdiag := exp_toMatrix_eq_diagonal v (d w) _ fun i => hv i w hw
  have key (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) (coverD P w) = 1)
      (hs : Real.cos s = 1 ∨ Real.cos s = -1) :
      NormedSpace.exp (LinearMap.toMatrix v v (d w)) =
        Matrix.diagonal fun _ => ((Real.cos s : ℝ) : ℂ) := by
    rw [hdiag]
    congr 1
    funext i
    obtain ⟨m, hm⟩ := hper i u h1
    change Complex.exp (Complex.I * ((ν i u : ℝ) : ℂ)) = _
    rw [hm]
    exact cexp_shift s hs m
  have hz1 := (spinCover P).nontrivial
  constructor
  · intro he
    have h1 := exp_G_eq_one w (.inl he)
    rcases cover_exp_period hθ w hw h1 with ⟨-, hc⟩ | ⟨he', -⟩
    · rw [key h1 (.inl hc), hc]; simp
    · exact absurd (he'.symm.trans he) hz1
  · intro he
    have h1 := exp_G_eq_one w (.inr he)
    rcases cover_exp_period hθ w hw h1 with ⟨he', -⟩ | ⟨-, hc⟩
    · exact absurd (he.symm.trans he') hz1
    · rw [key h1 (.inr hc), hc]
      rw [← Matrix.diagonal_one]
      ext i j
      by_cases h : i = j <;> simp [h]

/-- **Torus case** for weights `(ν₀ - ρ_K) - ∑ n_α α` with `ν₀` integral on periods. -/
theorem torus_exp {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (v : Module.Basis ι ℂ V)
    (d : (spinCover P).H.E →ₗ[ℝ] Module.End ℂ V) (ν : ι → Weight P)
    (hv : ∀ i w (hw : coverD P w ∈ torusLie P),
      d w (v i) = (Complex.I * (ν i ⟨coverD P w, hw⟩ : ℂ)) • v i)
    (ν₀ : Weight P)
    (hν₀ : ∀ u : torusLie P, mulInvariantExp (I := model P.group.E) (G := P.group.G)
      (u : P.group.E) = 1 → ∃ m : ℤ, ν₀ u = 2 * Real.pi * m)
    (n : ι → Φ → ℕ) (hν : ∀ i, ν i = (ν₀ - rhoK P) - ∑ α, n i α • (α : Weight P))
    (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P) :
    (mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w = 1 →
      NormedSpace.exp (LinearMap.toMatrix v v (d w)) = 1) ∧
    (mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w =
        (spinCover P).z → NormedSpace.exp (LinearMap.toMatrix v v (d w)) = -1) :=
  torus_exp_of_period hθ v d ν hv (fun i u hu => by
    rw [hν i]; exact weight_period hθ ν₀ hν₀ (n i) u hu) w hw

end Torus

/-! ### Reduction to the torus by conjugation -/

/-- The chamber point is regular in `𝔨`: its centralizer in `𝔨` is `Lie(T_K)`. -/
theorem mem_torusLie_of_bracket_chamber (x : P.group.E) (hx : x ∈ sigmaEigenspace P 1)
    (h : groupBracket P.group (chamberPoint P : P.group.E) x = 0) : x ∈ torusLie P := by
  obtain ⟨R⟩ := exists_rootFrame P
  have hu := (chamberPoint P).prop
  have hpos (α : Φ) : (α : Weight P) (chamberPoint P) ≠ 0 :=
    ((positiveRootsK_finite P).mem_toFinset.mp α.prop).2.ne'
  have h0 (z : P.group.E) : P.B (chamberPoint P : P.group.E) (groupBracket P.group z x) = 0 := by
    have h1 := metric_bracket P (chamberPoint P : P.group.E) x z
    have h2 : P.B (0 : P.group.E) z = 0 := LinearMap.map_zero₂ P.B z
    have h3 : P.B (chamberPoint P : P.group.E) (-groupBracket P.group x z) =
        -P.B (chamberPoint P : P.group.E) (groupBracket P.group x z) :=
      (P.B (chamberPoint P : P.group.E)).map_neg _
    rw [h, h2] at h1
    rw [groupBracket_skew P z x, h3, ← h1, neg_zero]
  have hx' (α : Φ) : P.B x (R.x α) = 0 := by
    have h1 := R.metric_torus_bracket_y _ hu α x
    rw [h0, P.symmB (R.x α) x] at h1
    have : (α : Weight P) (chamberPoint P) * P.B x (R.x α) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (hpos α)
  have hy' (α : Φ) : P.B x (R.y α) = 0 := by
    have h1 := R.metric_torus_bracket_x _ hu α x
    rw [h0, P.symmB (R.y α) x] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (hpos α)
  rw [R.expand x hx]
  simp only [hx', hy', zero_smul, add_zero, Finset.sum_const_zero]
  exact prT_mem P x

section General
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} [Fintype ι] [DecidableEq ι]
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- **Reduction to the torus.** For a Lie algebra representation `d` of `𝔨̂`, the period
conditions of `integrate_cover_irreducible'` hold for all `w` as soon as they hold for `w` over
`Lie(T_K)`. -/
theorem exp_of_torus (v : Module.Basis ι ℂ V)
    (d : (spinCover P).H.E →ₗ[ℝ] Module.End ℂ V)
    (hbr : ∀ a b, d (groupBracket (spinCover P).H a b) = d a * d b - d b * d a)
    (htor : ∀ w, coverD P w ∈ torusLie P →
      (mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w = 1 →
        NormedSpace.exp (LinearMap.toMatrix v v (d w)) = 1) ∧
      (mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w =
          (spinCover P).z → NormedSpace.exp (LinearMap.toMatrix v v (d w)) = -1))
    (w : (spinCover P).H.E) :
    (mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w = 1 →
      NormedSpace.exp (LinearMap.toMatrix v v (d w)) = 1) ∧
    (mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w =
        (spinCover P).z → NormedSpace.exp (LinearMap.toMatrix v v (d w)) = -1) := by
  let : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let U := (spinCover P).H
  let d' : U.E →ₗ[ℝ] Matrix ι ι ℂ :=
    ((LinearMap.toMatrix v v).toLinearMap.restrictScalars ℝ).comp d
  have hd' (a : U.E) : d' a = LinearMap.toMatrix v v (d a) := rfl
  have hbr' : ∀ a b, d' (groupBracket U a b) = d' a * d' b - d' b * d' a := fun a b => by
    rw [hd', hd', hd', hbr, map_sub, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]
  let D := CoverIntegration.lieRepOf d' hbr'
  let e := lieCoords U
  have hD (Y : LeftInvariantDerivation (model U.E) U.G) : D Y = d' (e Y) := rfl
  have hexp (Y : LeftInvariantDerivation (model U.E) U.G) :
      lieExp Y = mulInvariantExp (I := model U.E) (G := U.G) (e Y : U.E) := by
    have h := lieExp_coords U Y 1
    rwa [one_smul, one_smul] at h
  -- a lift of the chamber point
  have hch : (chamberPoint P : P.group.E) ∈ LinearMap.range (coverD P).toLinearMap := by
    rw [range_coverD]; exact torusLie_le P (chamberPoint P).prop
  obtain ⟨y0, hy0⟩ := hch
  obtain ⟨Y0, hY0⟩ : ∃ Y0, (e Y0 : U.E) = y0 := ⟨e.symm y0, e.apply_symm_apply y0⟩
  obtain ⟨W, hW⟩ : ∃ W, (e W : U.E) = w := ⟨e.symm w, e.apply_symm_apply w⟩
  -- Hunt's lemma
  obtain ⟨g, hg⟩ := W.exists_Ad_lie_eq_zero Y0
  obtain ⟨g', hg'0, hAd⟩ : ∃ g' : U.G, g' ∈ connectedComponent (1 : U.G) ∧
      Ad (I := model U.E) g' (W) = Ad (I := model U.E) g (W) := by
    rcases CoverIntegration.cover_component P g with h | h
    · exact ⟨g, h, rfl⟩
    · refine ⟨_, h, ?_⟩
      rw [Ad_mul, LieEquiv.trans_apply]
      exact Ad_apply_eq_self_of_mem_center
        (Subgroup.mem_center_iff.mpr fun x => (CoverIntegration.cover_z_mul_comm P x).symm) _
  set X' := Ad (I := model U.E) g' (W) with hX'
  have hw' : coverD P (e X') ∈ torusLie P := by
    apply mem_torusLie_of_bracket_chamber _ (coverD_mem P _)
    have h1 : groupBracket U (e X') y0 = 0 := by
      have h2 := e.map_lie X' (Y0)
      have hX0 : ⁅X', Y0⁆ = 0 := by rw [hAd, hg]
      rw [hX0, map_zero, hY0] at h2
      exact h2.symm
    have h3 := coverD_bracket P (e X') y0
    rw [h1, map_zero] at h3
    rw [← hy0, groupBracket_skew]
    change -groupBracket P.group (coverD P (e X')) (coverD P y0) = 0
    rw [← h3, neg_zero]
  obtain ⟨u, hu⟩ := CoverIntegration.exists_lift (d := D) hg'0
  have hconj := CoverIntegration.graphs_conj (CoverIntegration.expGroup_le _ _ hu) (W)
  rw [← hX'] at hconj
  have hconj' : expUnit (D (W)) = u⁻¹ * expUnit (D X') * u := by
    rw [hconj]; group
  have hE (Y : LeftInvariantDerivation (model U.E) U.G) :
      ((expUnit (D Y) : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) =
        NormedSpace.exp (LinearMap.toMatrix v v (d (e Y))) := by
    rw [expUnit_coe]; rfl
  have hDw : NormedSpace.exp (LinearMap.toMatrix v v (d w)) =
      ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) *
        NormedSpace.exp (LinearMap.toMatrix v v (d (e X'))) * u := by
    calc NormedSpace.exp (LinearMap.toMatrix v v (d w))
        = ((expUnit (D W) : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by rw [hE, hW]
      _ = ((u⁻¹ * expUnit (D X') * u : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by rw [hconj']
      _ = _ := by rw [Units.val_mul, Units.val_mul, hE]
  have hexpX' (c : U.G) (hc : ∀ x : U.G, c * x = x * c)
      (hw : mulInvariantExp (I := model U.E) (G := U.G) w = c) :
      mulInvariantExp (I := model U.E) (G := U.G) (e X') = c := by
    rw [← hexp, hX', ← conj_lieExp, hexp, hW, hw, ← hc, mul_inv_cancel_right]
  constructor
  · intro hw
    rw [hDw, (htor _ hw').1 (hexpX' 1 (fun x => by simp) hw)]
    simp
  · intro hw
    rw [hDw, (htor _ hw').2 (hexpX' _ (CoverIntegration.cover_z_mul_comm P) hw)]
    simp

end General

section Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Period conditions for an abstract highest weight module.** A Lie algebra representation
`d` of `𝔨̂` with a basis `v` of torus weight vectors of weights `(ν₀ - ρ_K) - ∑ n_α α`, `ν₀`
integral on the periods of `exp_G`, satisfies both period hypotheses of
`integrate_cover_irreducible'`. -/
theorem module_periods (v : Module.Basis ι ℂ V)
    (d : (spinCover P).H.E →ₗ[ℝ] Module.End ℂ V)
    (hbr : ∀ a b, d (groupBracket (spinCover P).H a b) = d a * d b - d b * d a)
    (ν : ι → Weight P)
    (hv : ∀ i w (hw : coverD P w ∈ torusLie P),
      d w (v i) = (Complex.I * (ν i ⟨coverD P w, hw⟩ : ℂ)) • v i)
    (ν₀ : Weight P)
    (hν₀ : ∀ u : torusLie P, mulInvariantExp (I := model P.group.E) (G := P.group.G)
      (u : P.group.E) = 1 → ∃ m : ℤ, ν₀ u = 2 * Real.pi * m)
    (n : ι → Φ → ℕ) (hν : ∀ i, ν i = (ν₀ - rhoK P) - ∑ α, n i α • (α : Weight P)) :
    (∀ w, mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w = 1 →
      NormedSpace.exp (LinearMap.toMatrix v v (d w)) = 1) ∧
    (∀ w, mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w =
      (spinCover P).z → NormedSpace.exp (LinearMap.toMatrix v v (d w)) = -1) := by
  obtain ⟨r, k, θ, b, hθ⟩ := exists_spinFrame P
  have h := fun w => exp_of_torus v d hbr
    (fun w hw => torus_exp hθ v d ν hv ν₀ hν₀ n hν w hw) w
  exact ⟨fun w => (h w).1, fun w => (h w).2⟩

/-- **Integration of an abstract irreducible highest weight module** of `𝔨̂` to a smooth unitary
representation of the spin cover with central sign `-1`. -/
theorem integrate_module (v : Module.Basis ι ℂ V) [FiniteDimensional ℂ V]
    (d : (spinCover P).H.E →ₗ[ℝ] Module.End ℂ V)
    (hbr : ∀ a b, d (groupBracket (spinCover P).H a b) = d a * d b - d b * d a)
    (ν : ι → Weight P)
    (hv : ∀ i w (hw : coverD P w ∈ torusLie P),
      d w (v i) = (Complex.I * (ν i ⟨coverD P w, hw⟩ : ℂ)) • v i)
    (ν₀ : Weight P)
    (hν₀ : ∀ u : torusLie P, mulInvariantExp (I := model P.group.E) (G := P.group.G)
      (u : P.group.E) = 1 → ∃ m : ℤ, ν₀ u = 2 * Real.pi * m)
    (n : ι → Φ → ℕ) (hν : ∀ i, ν i = (ν₀ - rhoK P) - ∑ α, n i α • (α : Weight P))
    (hirr : ∀ S : Submodule ℂ V, (∀ a, ∀ x ∈ S, d a x ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ ρ : UnitaryRep (spinCover P).H, ρ.act (spinCover P).z = -1 ∧
      ∃ e : V ≃ₗ[ℂ] ρ.V, ∀ w x, repD ρ w (e x) = e (d w x) := by
  obtain ⟨h1, hz⟩ := module_periods v d hbr ν hv ν₀ hν₀ n hν
  exact CoverUnitarize.integrate_cover_irreducible' P V v d hbr h1 hz hirr

end Module

end CoverModulePeriods
end CartanDetection
