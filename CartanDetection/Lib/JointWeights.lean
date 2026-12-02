module
public import CartanDetection.Lib.ToralCasimir

/-! Simultaneous diagonalization of a commuting linear family of skew-adjoint operators: a basis
of weight vectors, with real weights. -/
@[expose] public section
noncomputable section
open Module
open scoped InnerProductSpace
namespace CartanDetection
namespace JointWeights

variable {T V : Type*} [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (R : T →ₗ[ℝ] (V →L[ℂ] V))
  (hsk : ∀ u v w, ⟪R u v, w⟫_ℂ = -⟪v, R u w⟫_ℂ)
  (hc : ∀ u u' v, R u (R u' v) = R u' (R u v))

include hsk hc

/-- Every nonzero invariant subspace contains a weight vector. -/
theorem exists_weight (W : Submodule ℂ V) (hW : W ≠ ⊥) (hinv : ∀ u, ∀ v ∈ W, R u v ∈ W) :
    ∃ (μ : Module.Dual ℝ T) (v : V), v ∈ W ∧ v ≠ 0 ∧
      ∀ u : T, R u v = (Complex.I * (μ u : ℂ)) • v := by
  let bt := Module.finBasis ℝ T
  let S (j : Fin (Module.finrank ℝ T)) : V →ₗ[ℂ] V := (-Complex.I) • (R (bt j) : V →ₗ[ℂ] V)
  have hTs (j) : (S j).IsSymmetric := by
    intro v w
    change ⟪(-Complex.I) • R (bt j) v, w⟫_ℂ = ⟪v, (-Complex.I) • R (bt j) w⟫_ℂ
    rw [inner_smul_left, inner_smul_right, hsk]
    simp
  have hTc (i j) : S i ∘ₗ S j = S j ∘ₗ S i := by
    apply LinearMap.ext; intro v
    change (-Complex.I) • R (bt i) ((-Complex.I) • R (bt j) v) =
      (-Complex.I) • R (bt j) ((-Complex.I) • R (bt i) v)
    rw [map_smul, map_smul, hc]
  obtain ⟨γ, v, hv, hv0, hγ⟩ := ToralCasimir.exists_joint_eigenvector S hTs hTc W hW
    (fun j w hw => W.smul_mem _ (hinv _ w hw))
  have hγ' (j) : (-Complex.I) • R (bt j) v = γ j • v := hγ j
  have hreal (j) : ((γ j).re : ℂ) = γ j := by
    have h1 := hTs j v v
    change ⟪(-Complex.I) • R (bt j) v, v⟫_ℂ = ⟪v, (-Complex.I) • R (bt j) v⟫_ℂ at h1
    rw [hγ', inner_smul_left, inner_smul_right] at h1
    have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv0
    exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ hvv h1)
  let μ : Module.Dual ℝ T := bt.constr ℝ (fun j => (γ j).re)
  refine ⟨μ, v, hv, hv0, ?_⟩
  have hb (j) : R (bt j) v = (Complex.I * (μ (bt j) : ℂ)) • v := by
    have h2 : R (bt j) v = Complex.I • (-Complex.I) • R (bt j) v := by rw [smul_smul]; simp
    rw [h2, hγ', smul_smul, bt.constr_basis, hreal]
  let f1 : T →ₗ[ℝ] V :=
    { toFun := fun u => R u v
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
  let f2 : T →ₗ[ℝ] V :=
    { toFun := fun u => (Complex.I * (μ u : ℂ)) • v
      map_add' := fun a b => by simp [mul_add, add_smul]
      map_smul' := fun r a => by
        simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply]
        rw [← Complex.coe_smul, smul_smul]; ring_nf }
  have hf : f1 = f2 := bt.ext hb
  exact fun u => DFunLike.congr_fun hf u

theorem exists_orthonormal_weights (m : ℕ) :
    ∀ (W : Submodule ℂ V), (∀ u, ∀ v ∈ W, R u v ∈ W) → finrank ℂ W = m →
      ∃ (v : Fin m → V) (μ : Fin m → Module.Dual ℝ T), (∀ i, v i ∈ W) ∧ Orthonormal ℂ v ∧
        ∀ i u, R u (v i) = (Complex.I * (μ i u : ℂ)) • v i := by
  induction m with
  | zero =>
    intro W _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0⟩
  | succ m ih =>
    intro W hinv hm
    have hW : W ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hm
      omega
    obtain ⟨μ₀, w, hw, hw0, hμ₀⟩ := exists_weight R hsk hc W hW hinv
    let v₀ : V := (‖w‖⁻¹ : ℂ) • w
    have hn : ‖v₀‖ = 1 := by
      rw [norm_smul]
      have : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      simp [this]
    have hv₀ : v₀ ∈ W := W.smul_mem _ hw
    have hv₀0 : v₀ ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
    have hμv (u : T) : R u v₀ = (Complex.I * (μ₀ u : ℂ)) • v₀ := by
      change R u ((‖w‖⁻¹ : ℂ) • w) = _
      rw [map_smul, hμ₀, smul_comm]
    let W' : Submodule ℂ V := (ℂ ∙ v₀)ᗮ ⊓ W
    have hinv' : ∀ u, ∀ x ∈ W', R u x ∈ W' := by
      intro u x hx
      have hx' := Submodule.mem_inf.mp hx
      refine Submodule.mem_inf.mpr ⟨?_, hinv u x hx'.2⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have h0 : ⟪v₀, x⟫_ℂ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx'.1)
      have h1 := hsk u v₀ x
      rw [hμv, inner_smul_left, h0, mul_zero] at h1
      exact neg_eq_zero.mp h1.symm
    have hle : (ℂ ∙ v₀) ≤ W := (Submodule.span_singleton_le_iff_mem _ _).mpr hv₀
    have hdim : finrank ℂ W' = m := by
      have h : finrank ℂ ↥(ℂ ∙ v₀) + finrank ℂ ↥W' = finrank ℂ ↥W :=
        Submodule.finrank_add_inf_finrank_orthogonal hle
      rw [finrank_span_singleton hv₀0, hm] at h
      omega
    obtain ⟨v, μ, hv, hon, hμ⟩ := ih W' hinv' hdim
    refine ⟨Fin.cons v₀ v, Fin.cons μ₀ μ, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hv₀ (fun j => ?_) i
      exact (Submodule.mem_inf.mp (hv j)).2
    · rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Fin.cons_zero, ite_true]
          rw [inner_self_eq_norm_sq_to_K, hn]; simp
        · simp only [Fin.cons_zero, Fin.cons_succ]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (Fin.succ_ne_zero j').symm)]
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.mem_inf.mp (hv j')).1
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Fin.cons_zero, Fin.cons_succ]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (Fin.succ_ne_zero i'))]
          exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Submodule.mem_inf.mp (hv i')).1
        · simp only [Fin.cons_succ, Fin.succ_inj]
          exact (orthonormal_iff_ite.mp hon) i' j'
    · intro i u
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hμv u
      · exact hμ j u

/-- A basis of weight vectors. -/
theorem exists_weight_basis :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (μ : Fin (finrank ℂ V) → Module.Dual ℝ T),
      ∀ i u, R u (b i) = (Complex.I * (μ i u : ℂ)) • b i := by
  obtain ⟨v, μ, _, hon, hμ⟩ := exists_orthonormal_weights R hsk hc (finrank ℂ V) ⊤
    (fun _ _ _ => Submodule.mem_top) (finrank_top ℂ V)
  have hli := hon.linearIndependent
  have hsp : Submodule.span ℂ (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  refine ⟨Basis.mk hli hsp.ge, μ, fun i u => ?_⟩
  rw [Basis.mk_apply]
  exact hμ i u

end JointWeights
end CartanDetection
