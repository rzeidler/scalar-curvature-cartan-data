module
public import CartanDetection.Lib.Construction
public import CartanDetection.Lib.TorusProjection

/-! Exponentiation of eigenvectors of the differential of a unitary representation, and the
resulting expression of the Lie algebra character (and its derivative) as an exponential sum
over a simultaneous eigenbasis. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
namespace CartanDetection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold in
/-- An eigenvector of `dρ(u)` with eigenvalue `m` is an eigenvector of `ρ(exp u)` with
eigenvalue `e^m`. -/
theorem act_exp_eigen {H : CompactLie} (ρ : UnitaryRep H) (u : H.E) (v : ρ.V) (m : ℂ)
    (h : repD ρ u v = m • v) :
    ρ.act (mulInvariantExp (I := model H.E) (G := H.G) u) v = Complex.exp m • v := by
  let γ (t : ℝ) : H.G := mulInvariantExp (I := model H.E) (G := H.G) (t • u)
  let y (t : ℝ) : ρ.V := ρ.act (γ t) v
  have hγ0 : γ 0 = 1 := by simp only [γ, zero_smul]; exact mulInvariantExp_zero
  have hadd (t s : ℝ) : γ (t + s) = γ t * γ s := mulInvariantExp_add_smul u t s
  have hd : HasDerivAt (fun t => ρ.act (γ t)) (repD ρ u) 0 :=
    (ρ.smooth.mdifferentiable (by simp) 1).hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero u
  let ev : (ρ.V →L[ℂ] ρ.V) →L[ℝ] ρ.V :=
    (ContinuousLinearMap.apply ℂ ρ.V v : (ρ.V →L[ℂ] ρ.V) →L[ℂ] ρ.V).restrictScalars ℝ
  have hy (t : ℝ) : HasDerivAt y (m • y t) t := by
    let A : ρ.V →L[ℝ] ρ.V := (ρ.act (γ t)).restrictScalars ℝ
    have h0 : HasDerivAt (fun s => A (ρ.act (γ s) v)) (A (repD ρ u v)) 0 :=
      (A.comp ev).hasFDerivAt.comp_hasDerivAt 0 hd
    have h1 : HasDerivAt (fun x : ℝ => A (ρ.act (γ (x + -t)) v)) (A (repD ρ u v)) t :=
      HasDerivAt.comp_add_const t (-t) (by rw [add_neg_cancel]; exact h0)
    have he : (fun x : ℝ => A (ρ.act (γ (x + -t)) v)) = y := by
      funext x
      change ρ.act (γ t) (ρ.act (γ (x + -t)) v) = ρ.act (γ x) v
      rw [← mul_apply_eq_comp, ← map_mul, ← hadd]
      congr 3
      ring
    have hv : A (repD ρ u v) = m • y t := by
      change ρ.act (γ t) (repD ρ u v) = m • ρ.act (γ t) v
      rw [h, map_smul]
    rw [he, hv] at h1
    exact h1
  let c (t : ℝ) : ℂ := Complex.exp (-(t : ℂ) * m)
  have hc (t : ℝ) : HasDerivAt c (c t * (-m)) t := by
    have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ) * m) (-m) t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).neg).mul_const m
      simpa using this
    exact h1.cexp
  have hz (t : ℝ) : HasDerivAt (fun t => c t • y t) 0 t := by
    have := (hc t).smul (hy t)
    convert this using 1
    rw [smul_smul, ← add_smul]
    rw [show c t * m + c t * -m = 0 by ring, zero_smul]
  have hconst := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
    (fun t => (hz t).deriv) 1 0
  have h1 : c 1 • y 1 = v := by
    refine hconst.trans ?_
    change Complex.exp (-((0 : ℝ) : ℂ) * m) • ρ.act (γ 0) v = v
    rw [hγ0, map_one]
    simp
  have hy1 : y 1 = ρ.act (mulInvariantExp (I := model H.E) (G := H.G) u) v := by
    change ρ.act (mulInvariantExp (I := model H.E) (G := H.G) ((1 : ℝ) • u)) v = _
    rw [one_smul]
  rw [← hy1]
  have h2 : Complex.exp m * c 1 = 1 := by
    change Complex.exp m * Complex.exp (-((1 : ℝ) : ℂ) * m) = 1
    rw [← Complex.exp_add]
    simp
  calc y 1 = (Complex.exp m * c 1) • y 1 := by rw [h2, one_smul]
    _ = Complex.exp m • v := by rw [mul_smul, h1]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold in
/-- The character at `u` in an eigenbasis of `dρ(u)` is the sum of the exponentials of the
eigenvalues. -/
theorem lieCharacter_eq_sum {H : CompactLie} (ρ : UnitaryRep H) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ ρ.V) (m : ι → ℂ) (u : H.E)
    (h : ∀ i, repD ρ u (b i) = m i • b i) :
    lieCharacter ρ u = ∑ i, Complex.exp (m i) := by
  classical
  unfold lieCharacter
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.repr (ρ.act (mulInvariantExp (I := model H.E) (G := H.G) u) (b i)) i = _
  rw [act_exp_eigen ρ u (b i) (m i) (h i)]
  simp

/-- The character in an eigenbasis indexed by `Fin (finrank ℂ ρ.V)`. -/
theorem lieCharacter_eq_sum_fin {H : CompactLie} (ρ : UnitaryRep H)
    (b : Module.Basis (Fin (Module.finrank ℂ ρ.V)) ℂ ρ.V) (m : Fin (Module.finrank ℂ ρ.V) → ℂ)
    (u : H.E) (h : ∀ i, repD ρ u (b i) = m i • b i) :
    lieCharacter ρ u = ∑ i, Complex.exp (m i) :=
  lieCharacter_eq_sum ρ b m u h

/-- The derivative of the character along a direction that is diagonal in the same
eigenbasis. -/
theorem characterDerivative_eq_sum {H : CompactLie} (ρ : UnitaryRep H) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ ρ.V) (mu mb : ι → ℂ) (bdir u : H.E)
    (hu : ∀ i, repD ρ u (b i) = mu i • b i) (hb : ∀ i, repD ρ bdir (b i) = mb i • b i) :
    characterDerivative ρ bdir u = ∑ i, mb i * Complex.exp (mu i) := by
  unfold characterDerivative
  have hf : (fun s : ℝ => lieCharacter ρ (u + s • bdir)) =
      fun s : ℝ => ∑ i, Complex.exp (mu i + (s : ℂ) * mb i) := by
    funext s
    refine lieCharacter_eq_sum ρ b _ _ fun i => ?_
    rw [map_add, map_smul, add_apply, smul_apply,
      hu, hb, add_smul, mul_smul]
    rfl
  rw [hf]
  have hd : HasDerivAt (fun s : ℝ => ∑ i, Complex.exp (mu i + (s : ℂ) * mb i))
      (∑ i, Complex.exp (mu i + ((0 : ℝ) : ℂ) * mb i) * mb i) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => mu i + (s : ℂ) * mb i) (mb i) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (mb i)).const_add (mu i)
      simpa using this
    exact h1.cexp
  rw [hd.deriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

end CartanDetection
