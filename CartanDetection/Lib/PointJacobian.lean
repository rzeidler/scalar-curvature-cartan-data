module
public import CartanDetection.Lib.ConstructionAssembly
public import CartanDetection.Lib.PointPresentation
public import CartanDetection.Lib.SupportBounds

/-! The Jacobian of the fundamental characters for the trivial presentation of the point by a
compact simply connected group `H` (so `K = H` and `T_K` is a maximal torus of `H`). For a
fundamental datum on the ambient torus with the ambient chamber point:

* the number of fundamental representations is the rank of `T_K`;
* `ρ_K` is the sum of the restricted fundamental weights;
* the Jacobian determinant of the restricted fundamental characters along any basis of
  `Lie(T_K)` is a nonzero multiple of the Weyl denominator. Its only regular dominant weight is
  `ρ_K = ∑ μ_a`, the sum of the highest weights, with coefficient a nonzero multiple of
  `det(μ_a(b_l))`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
namespace CartanDetection
namespace PointJacobian

variable (H : CompactLie) [SimplyConnectedSpace H.G]
  (d : FundamentalData (pointPresentation H).group (ambientTorus (pointPresentation H))
    (ambientChamberPoint (pointPresentation H)))

set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite (pointPresentation H)).toFinset
set_option quotPrecheck false in
local notation "TA" => subgroupLie (pointPresentation H).group (ambientTorus (pointPresentation H))

set_option quotPrecheck false in
/-- The inclusion of `Lie(T_K)` into the Lie algebra of the ambient torus. -/
local notation "incl" => Submodule.inclusion (torusLie_le_ambient (pointPresentation H))

/-! ### The involution is trivial -/

theorem dsigma_eq (x : (pointPresentation H).group.E) : dsigma (pointPresentation H) x = x := by
  rw [dsigma_apply]
  exact congrArg (fun f => f x) (mfderiv_id (I := model H.E) (x := (1 : H.G)))

theorem mem_sigmaEigenspace (x : (pointPresentation H).group.E) :
    x ∈ sigmaEigenspace (pointPresentation H) 1 :=
  (mem_sigmaEigenspace_one _ x).mpr (dsigma_eq H x)

theorem swap_eq (j : Fin d.rank) : InvolutionData.swap (pointPresentation H) d j = j :=
  d.root_injective (by
    rw [InvolutionData.root_swap]
    ext u
    rw [InvolutionData.twist_apply]
    exact congrArg (d.root j) (Subtype.ext (dsigma_eq H u.val)))

/-- The number of fundamental representations is the rank of the maximal torus. -/
theorem rank_eq : d.rank = finrank ℝ (torusLie (pointPresentation H)) := by
  rw [InvolutionData.finrank_torusLie (pointPresentation H) d]
  simp [swap_eq H d]

/-! ### `Lie(T_K)` is the Lie algebra of the ambient torus -/

include d in
theorem incl_bijective : Function.Bijective incl := by
  refine ⟨Submodule.inclusion_injective _, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (Submodule.inclusion_injective _)
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective
    (f := Submodule.inclusion (torusLie_le_ambient (pointPresentation H)))
    (Submodule.inclusion_injective _)) ?_
  rw [← rank_eq H d]
  exact InvolutionData.finrank_le_rank _ d

/-- The inclusion of `Lie(T_K)` into the Lie algebra of the ambient torus, as an isomorphism. -/
def inclEquiv : torusLie (pointPresentation H) ≃ₗ[ℝ] TA :=
  LinearEquiv.ofBijective incl (incl_bijective H d)

theorem inclEquiv_apply (u : torusLie (pointPresentation H)) : inclEquiv H d u = incl u := rfl

theorem incl_inclEquiv_symm (w : TA) : incl ((inclEquiv H d).symm w) = w :=
  (inclEquiv H d).apply_symm_apply w

theorem inclEquiv_symm_incl (u : torusLie (pointPresentation H)) :
    (inclEquiv H d).symm (incl u) = u :=
  (inclEquiv H d).symm_apply_apply u

/-! ### Positive roots -/

/-- The restriction of a positive root of `G` is a positive root of `K`. -/
theorem restrict_mem_Phi
    {β : TorusWeight (pointPresentation H).group (ambientTorus (pointPresentation H))}
    (hβ : β ∈ adjointRoots _ _ ⊤) (hpos : 0 < β (ambientChamberPoint (pointPresentation H))) :
    β ∘ₗ incl ∈ Φ := by
  obtain ⟨hne, x, -, y, -, hx, hxy⟩ := restrict_mem_adjointRoots _ β hβ
  exact (mem_Phi_iff _).mpr ⟨⟨hne, x, mem_sigmaEigenspace H x, y, mem_sigmaEigenspace H y, hx, hxy⟩,
    hpos⟩

/-- A positive root of `K` extends to a positive root of `G`. -/
theorem extend_mem_PhiG {α : Weight (pointPresentation H)} (hα : α ∈ Φ) :
    α ∘ₗ (inclEquiv H d).symm.toLinearMap ∈ RhoIntegrality.PhiG (pointPresentation H) := by
  obtain ⟨⟨hne, x, -, y, -, hx, hxy⟩, hpos⟩ := (mem_Phi_iff _).mp hα
  refine (RhoIntegrality.mem_PhiG _ _).mpr ⟨⟨fun h0 => hne ?_, x, trivial, y, trivial, hx,
    fun w => ?_⟩, ?_⟩
  · ext u
    exact (congrArg α (inclEquiv_symm_incl H d u)).symm.trans (LinearMap.congr_fun h0 (incl u))
  · have h := hxy ((inclEquiv H d).symm w)
    have hw : (((inclEquiv H d).symm w : torusLie (pointPresentation H)) :
        (pointPresentation H).group.E) = w.1 :=
      congrArg Subtype.val (incl_inclEquiv_symm H d w)
    rw [hw] at h
    exact h
  · change 0 < α ((inclEquiv H d).symm (incl (chamberPoint (pointPresentation H))))
    rw [inclEquiv_symm_incl]
    exact hpos

include d in
theorem sum_Phi_eq (X : torusLie (pointPresentation H)) :
    ∑ α ∈ Φ, α X = ∑ β ∈ RhoIntegrality.PhiG (pointPresentation H), β (incl X) := by
  symm
  refine Finset.sum_nbij' (fun β => β ∘ₗ incl) (fun α => α ∘ₗ (inclEquiv H d).symm.toLinearMap)
    (fun β hβ => ?_) (fun α hα => extend_mem_PhiG H d hα) (fun β _ => ?_) (fun α _ => ?_)
    (fun β _ => rfl)
  · obtain ⟨h1, h2⟩ := (RhoIntegrality.mem_PhiG _ _).mp hβ
    exact restrict_mem_Phi H h1 h2
  · ext w
    exact congrArg β (incl_inclEquiv_symm H d w)
  · ext u
    change α ((inclEquiv H d).symm (incl u)) = α u
    rw [inclEquiv_symm_incl]

/-- `ρ_K` is the sum of the restricted fundamental weights. -/
theorem rhoK_eq_sum : rhoK (pointPresentation H) =
    ∑ a, d.weight a ∘ₗ Submodule.inclusion (torusLie_le_ambient (pointPresentation H)) := by
  ext X
  rw [SupportBounds.rhoK_apply, sum_Phi_eq H d, SupportBounds.sum_PhiG_eq d, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply]
  ring

/-! ### Restricted weights of the fundamental representations -/

/-- A restricted simple root of `G` is a positive root of `K`. -/
theorem restrict_root_mem_Phi (k : Fin d.rank) : d.root k ∘ₗ incl ∈ Φ :=
  restrict_mem_Phi H (d.root_mem k).1.1 (d.root_pos k)

/-- A weight of `d.rep a` on `Lie(T_K)` is the restricted highest weight minus an
`ℕ`-combination of restricted simple roots. -/
theorem restrict_weight_sub (a : Fin d.rank) {μ : Weight (pointPresentation H)}
    {x : (d.rep a).V} (hx0 : x ≠ 0)
    (hx : ∀ u : torusLie (pointPresentation H),
      repD (d.rep a) (u : (pointPresentation H).group.E) x = (Complex.I * (μ u : ℂ)) • x) :
    ∃ f : Fin d.rank → ℕ, d.weight a ∘ₗ incl - μ = ∑ k, f k • (d.root k ∘ₗ incl) := by
  have hmem : μ ∘ₗ (inclEquiv H d).symm.toLinearMap ∈
      repWeights (ambientTorus (pointPresentation H)) (d.rep a) := by
    refine ⟨x, hx0, fun w => ?_⟩
    have h := hx ((inclEquiv H d).symm w)
    have hw : (((inclEquiv H d).symm w : torusLie (pointPresentation H)) :
        (pointPresentation H).group.E) = w.1 :=
      congrArg Subtype.val (incl_inclEquiv_symm H d w)
    rw [hw] at h
    exact h
  obtain ⟨f, hf⟩ := d.weight_sub a _ hmem
  refine ⟨f, LinearMap.ext fun u => ?_⟩
  have h := LinearMap.congr_fun hf (incl u)
  have hμ : (μ ∘ₗ (inclEquiv H d).symm.toLinearMap) (incl u) = μ u :=
    congrArg μ (inclEquiv_symm_incl H d u)
  rw [LinearMap.sub_apply, hμ] at h
  rw [LinearMap.sub_apply, LinearMap.comp_apply, h, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

/-- At the chamber point, a weight of `d.rep a` on `Lie(T_K)` is at most the restricted highest
weight, with equality only for the restricted highest weight. -/
theorem restrict_weight_le (a : Fin d.rank) {μ : Weight (pointPresentation H)}
    {x : (d.rep a).V} (hx0 : x ≠ 0)
    (hx : ∀ u : torusLie (pointPresentation H),
      repD (d.rep a) (u : (pointPresentation H).group.E) x = (Complex.I * (μ u : ℂ)) • x) :
    μ (chamberPoint _) ≤ (d.weight a ∘ₗ incl) (chamberPoint _) ∧
      (μ (chamberPoint _) = (d.weight a ∘ₗ incl) (chamberPoint _) → μ = d.weight a ∘ₗ incl) := by
  obtain ⟨f, hf⟩ := restrict_weight_sub H d a hx0 hx
  have h := LinearMap.congr_fun hf (chamberPoint _)
  rw [LinearMap.sub_apply, LinearMap.sum_apply] at h
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ (f k • (d.root k ∘ₗ incl)) (chamberPoint _) := fun k _ => by
    rw [LinearMap.smul_apply]
    exact nsmul_nonneg (d.root_pos k).le _
  refine ⟨by linarith [Finset.sum_nonneg hnn], fun he => ?_⟩
  have h0 : ∑ k, (f k • (d.root k ∘ₗ incl)) (chamberPoint _) = 0 := by linarith
  have hf0 : ∀ k, f k = 0 := fun k => by
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 k (Finset.mem_univ k)
    rw [LinearMap.smul_apply, nsmul_eq_mul] at this
    exact_mod_cast (mul_eq_zero.mp this).resolve_right (d.root_pos k).ne'
  have : d.weight a ∘ₗ incl - μ = 0 := by simp [hf, hf0]
  exact (sub_eq_zero.mp this).symm

/-- A weight of the Jacobian determinant is `ρ_K` minus a sum of positive roots. -/
theorem negConeK_of_coeff_ne_zero (b : Fin d.rank → torusLie (pointPresentation H))
    {ν : Weight (pointPresentation H)}
    (hν : (ConstructionAssembly.jac b
      (fun a => fch (pointPresentation H) (d.rep a))).det.coeff ν ≠ 0) :
    -rhoK (pointPresentation H) + ν ∈ negConeK (pointPresentation H) := by
  obtain ⟨μ, hμ, rfl⟩ := ConstructionAssembly.support_det_jac b d.rep hν
  choose x hx0 hx using hμ
  choose f hf using fun a => restrict_weight_sub H d a (hx0 a) (hx a)
  have e : -rhoK (pointPresentation H) + ∑ a, μ a =
      ∑ a, ∑ k, f a k • (-(d.root k ∘ₗ incl)) := by
    rw [rhoK_eq_sum H d, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← neg_sub, hf a, ← Finset.sum_neg_distrib]
    simp only [smul_neg]
  rw [e]
  refine AddSubmonoid.sum_mem _ fun a _ => AddSubmonoid.sum_mem _ fun k _ =>
    AddSubmonoid.nsmul_mem _ ?_ _
  exact AddSubmonoid.subset_closure
    (Set.mem_image_of_mem _ (Finset.mem_coe.mpr (restrict_root_mem_Phi H d k)))

/-- The restricted highest weight occurs among the basis weights of `d.rep a`. -/
theorem exists_repBasisWeights_eq (a : Fin d.rank) :
    ∃ i, repBasisWeights (pointPresentation H) (d.rep a) i = d.weight a ∘ₗ incl := by
  classical
  set B := repBasis (pointPresentation H) (d.rep a)
  set x := d.vector a
  obtain ⟨i, hi⟩ : ∃ i, B.repr x i ≠ 0 := by
    by_contra! h
    exact d.vector_ne a (B.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  refine ⟨i, LinearMap.ext fun u => ?_⟩
  have h1 : repD (d.rep a) (u : (pointPresentation H).group.E) x = ∑ j, (B.repr x j *
      (Complex.I * (repBasisWeights (pointPresentation H) (d.rep a) j u : ℂ))) • B j := by
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, (repBasisWeights_spec (pointPresentation H) (d.rep a)).1 j u, smul_smul]
  have h2 := congrArg (fun y => B.repr y i) ((d.vector_eq a (incl u)).symm.trans h1)
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.repr_sum_self] at h2
  have h3 := mul_right_cancel₀ hi (h2.trans (mul_comm _ _))
  have h4 := mul_left_cancel₀ Complex.I_ne_zero h3
  exact_mod_cast h4.symm

/-! ### Leading terms of formal exponential sums -/

section Leading
open ConstructionAssembly
variable {X : SymmetricSpace} {P : Presentation X} (u : torusLie P)

theorem mul_mem_supp_le_lt {r s : ℝ} {x y : AddMonoidAlgebra ℂ (Weight P)}
    (hx : x ∈ supp {ν : Weight P | ν u ≤ r}) (hy : y ∈ supp {ν : Weight P | ν u < s}) :
    x * y ∈ supp {ν : Weight P | ν u < r + s} := by
  refine supp_mono ?_ (mul_mem_supp hx hy)
  rintro _ ⟨μ, hμ, μ', hμ', rfl⟩
  simp only [Set.mem_ofPred_eq, LinearMap.add_apply] at hμ hμ' ⊢
  linarith

theorem mul_mem_supp_le_le {r s : ℝ} {x y : AddMonoidAlgebra ℂ (Weight P)}
    (hx : x ∈ supp {ν : Weight P | ν u ≤ r}) (hy : y ∈ supp {ν : Weight P | ν u ≤ s}) :
    x * y ∈ supp {ν : Weight P | ν u ≤ r + s} := by
  refine supp_mono ?_ (mul_mem_supp hx hy)
  rintro _ ⟨μ, hμ, μ', hμ', rfl⟩
  simp only [Set.mem_ofPred_eq, LinearMap.add_apply] at hμ hμ' ⊢
  linarith

/-- Products agree up to terms strictly below the sum of the bounds, if the factors do. -/
theorem prod_sub_prod_mem {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x y : ι → AddMonoidAlgebra ℂ (Weight P)) (r : ι → ℝ)
    (hy : ∀ i ∈ s, y i ∈ supp {ν : Weight P | ν u ≤ r i})
    (hxy : ∀ i ∈ s, x i - y i ∈ supp {ν : Weight P | ν u < r i}) :
    ∏ i ∈ s, y i ∈ supp {ν : Weight P | ν u ≤ ∑ i ∈ s, r i} ∧
      ∏ i ∈ s, x i - ∏ i ∈ s, y i ∈ supp {ν : Weight P | ν u < ∑ i ∈ s, r i} := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp⟩
    rw [Finset.prod_empty, Finset.sum_empty, AddMonoidAlgebra.one_def]
    exact single_mem_supp (by simp) _
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hy i (Finset.mem_insert_of_mem hi))
      (fun i hi => hxy i (Finset.mem_insert_of_mem hi))
    have hyj := hy j (Finset.mem_insert_self j s)
    have hxyj := hxy j (Finset.mem_insert_self j s)
    have hX : ∏ i ∈ s, x i ∈ supp {ν : Weight P | ν u ≤ ∑ i ∈ s, r i} := by
      have := Submodule.add_mem _ (supp_mono (S := {ν : Weight P | ν u < ∑ i ∈ s, r i})
        (T := {ν : Weight P | ν u ≤ ∑ i ∈ s, r i})
        (fun ν h => by simp only [Set.mem_ofPred_eq] at h ⊢; exact h.le) h2) h1
      rwa [sub_add_cancel] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    refine ⟨mul_mem_supp_le_le u hyj h1, ?_⟩
    have e : x j * ∏ i ∈ s, x i - y j * ∏ i ∈ s, y i =
        (∏ i ∈ s, x i) * (x j - y j) + y j * (∏ i ∈ s, x i - ∏ i ∈ s, y i) := by ring
    rw [e, add_comm (r j)]
    refine Submodule.add_mem _ (mul_mem_supp_le_lt u hX hxyj) ?_
    rw [add_comm]
    exact mul_mem_supp_le_lt u hyj h2

/-- Determinants agree up to terms strictly below the sum of the row bounds, if the entries do. -/
theorem det_sub_det_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M A : Matrix ι ι (AddMonoidAlgebra ℂ (Weight P))) (r : ι → ℝ)
    (hA : ∀ a l, A a l ∈ supp {ν : Weight P | ν u ≤ r a})
    (hMA : ∀ a l, M a l - A a l ∈ supp {ν : Weight P | ν u < r a}) :
    M.det - A.det ∈ supp {ν : Weight P | ν u < ∑ a, r a} := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [← smul_sub, Units.smul_def]
  refine zsmul_mem ?_ _
  have h := (prod_sub_prod_mem u Finset.univ (fun i => M (σ i) i) (fun i => A (σ i) i)
    (fun i => r (σ i)) (fun i _ => hA _ _) (fun i _ => hMA _ _)).2
  rwa [Equiv.sum_comp σ r] at h

end Leading

/-! ### The Jacobian -/

/-- The restricted highest weights are linearly independent along any basis of `Lie(T_K)`. -/
theorem det_weight_ne_zero (b : Basis (Fin d.rank) ℝ (torusLie (pointPresentation H))) :
    (Matrix.of fun a l => (d.weight a ∘ₗ incl) (b l)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv
  have hy : incl (∑ l, v l • b l) = 0 := by
    refine InvolutionData.eq_zero_of_weights _ d _ fun a => ?_
    have := congrFun hMv a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [← LinearMap.comp_apply, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hy' : ∑ l, v l • b l = 0 := Submodule.inclusion_injective _ (hy.trans (map_zero _).symm)
  exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent v hy')

/-- **The Jacobian of the fundamental characters is a nonzero multiple of the Weyl
denominator.** -/
theorem exists_det_jac_eq (b : Basis (Fin d.rank) ℝ (torusLie (pointPresentation H))) :
    ∃ c : ℂ, c ≠ 0 ∧
      (ConstructionAssembly.jac b (fun a => fch (pointPresentation H) (d.rep a))).det =
        c • weylElt (pointPresentation H) := by
  classical
  set M := ConstructionAssembly.jac b (fun a => fch (pointPresentation H) (d.rep a)) with hMdef
  -- the only regular dominant weight of the determinant is `ρ_K`
  have hexp : M.det = M.det.coeff (rhoK _) • weylElt (pointPresentation H) := by
    have h := (ConstructionAssembly.isAntiK_det_jac b d.rep).eq_sum_weylNum
    rw [Finset.sum_eq_single (rhoK _)] at h
    · rw [weylElt_eq_weylNum_rhoK]
      exact h
    · intro ν hν hne
      obtain ⟨hs, ho⟩ := Finset.mem_filter.mp hν
      exact absurd (eq_rhoK_of_mem_openChamberK ho
        (negConeK_of_coeff_ne_zero H d b (Finsupp.mem_support_iff.mp hs))) hne
    · intro hn
      rw [Finsupp.notMem_support_iff.mp fun hs =>
        hn (Finset.mem_filter.mpr ⟨hs, rhoK_mem_openChamberK⟩), zero_smul]
  refine ⟨M.det.coeff (rhoK _), ?_, hexp⟩
  -- the leading part of the Jacobian matrix at the chamber point
  set u := chamberPoint (pointPresentation H)
  set m : Fin d.rank → ℂ := fun a => ((Finset.univ.filter fun i =>
    repBasisWeights (pointPresentation H) (d.rep a) i = d.weight a ∘ₗ incl).card : ℂ) with hm
  set N : Matrix (Fin d.rank) (Fin d.rank) ℂ := Matrix.of fun a l =>
    (Complex.I * m a) * (((d.weight a ∘ₗ incl) (b l) : ℝ) : ℂ) with hN
  set A : Matrix (Fin d.rank) (Fin d.rank) (AddMonoidAlgebra ℂ (Weight (pointPresentation H))) :=
    Matrix.of fun a l => AddMonoidAlgebra.single (d.weight a ∘ₗ incl) (N a l) with hAdef
  have hA : ∀ a l, A a l ∈
      ConstructionAssembly.supp {ν : Weight _ | ν u ≤ (d.weight a ∘ₗ incl) u} := fun a l =>
    ConstructionAssembly.single_mem_supp (show (d.weight a ∘ₗ incl) u ≤ _ from le_rfl) _
  have hMA : ∀ a l, M a l - A a l ∈
      ConstructionAssembly.supp {ν : Weight _ | ν u < (d.weight a ∘ₗ incl) u} := by
    intro a l
    have hsplit : M a l = (∑ i ∈ Finset.univ.filter (fun i =>
        repBasisWeights (pointPresentation H) (d.rep a) i = d.weight a ∘ₗ incl),
          AddMonoidAlgebra.single (repBasisWeights (pointPresentation H) (d.rep a) i)
            (Complex.I * (repBasisWeights (pointPresentation H) (d.rep a) i (b l) : ℂ) * 1)) +
        ∑ i ∈ Finset.univ.filter (fun i =>
          ¬ repBasisWeights (pointPresentation H) (d.rep a) i = d.weight a ∘ₗ incl),
          AddMonoidAlgebra.single (repBasisWeights (pointPresentation H) (d.rep a) i)
            (Complex.I * (repBasisWeights (pointPresentation H) (d.rep a) i (b l) : ℂ) * 1) := by
      rw [Finset.sum_filter_add_sum_filter_not]
      simp only [hMdef, ConstructionAssembly.jac, Matrix.of_apply, fch, map_sum,
        ExpAlgebra.dirDeriv_single]
    have hlead : ∑ i ∈ Finset.univ.filter (fun i =>
        repBasisWeights (pointPresentation H) (d.rep a) i = d.weight a ∘ₗ incl),
          AddMonoidAlgebra.single (repBasisWeights (pointPresentation H) (d.rep a) i)
            (Complex.I * (repBasisWeights (pointPresentation H) (d.rep a) i (b l) : ℂ) * 1) =
        A a l := by
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
        AddMonoidAlgebra.smul_single, nsmul_eq_mul]
      simp only [hAdef, hN, hm, Matrix.of_apply]
      congr 1
      ring
    rw [hsplit, hlead, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun i hi => ConstructionAssembly.single_mem_supp ?_ _
    have hne := (Finset.mem_filter.mp hi).2
    obtain ⟨hle, heq⟩ := restrict_weight_le H d a ((repBasis _ (d.rep a)).ne_zero i)
      ((repBasisWeights_spec _ (d.rep a)).1 i)
    exact lt_of_le_of_ne hle fun h => hne (heq h)
  have hdiff := det_sub_det_mem u M A (fun a => (d.weight a ∘ₗ incl) u) hA hMA
  have hrho := rhoK_eq_sum H d
  -- the coefficient of `ρ_K` is that of the leading part
  have hcoeff : M.det.coeff (rhoK _) = A.det.coeff (rhoK _) := by
    by_contra hne
    have h := hdiff (rhoK _) (by
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      exact sub_ne_zero.mpr hne)
    simp only [Set.mem_ofPred_eq] at h
    rw [hrho, LinearMap.sum_apply] at h
    exact lt_irrefl _ h
  have hAdet : A.det = AddMonoidAlgebra.single (rhoK _) N.det := by
    have hA' : A = Matrix.of fun a l => AddMonoidAlgebra.single (d.weight a ∘ₗ incl) 1 *
        algebraMap ℂ (AddMonoidAlgebra ℂ (Weight (pointPresentation H))) (N a l) := by
      ext a l
      simp [hAdef, AddMonoidAlgebra.coe_algebraMap]
    have h := Matrix.det_mul_column (fun a => AddMonoidAlgebra.single (d.weight a ∘ₗ incl) (1 : ℂ))
      ((algebraMap ℂ (AddMonoidAlgebra ℂ (Weight (pointPresentation H)))).mapMatrix N)
    rw [← RingHom.map_det] at h
    rw [hA']
    refine h.trans ?_
    rw [AddMonoidAlgebra.prod_single, ← hrho, Finset.prod_const_one]
    simp [AddMonoidAlgebra.coe_algebraMap]
  rw [hcoeff, hAdet, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  -- the leading coefficient is nonzero
  have hN' : N = Matrix.of fun a l => (Complex.I * m a) *
      (Complex.ofRealHom.mapMatrix (Matrix.of fun a l => (d.weight a ∘ₗ incl) (b l))) a l := rfl
  rw [hN', Matrix.det_mul_column, ← RingHom.map_det]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => mul_ne_zero Complex.I_ne_zero ?_)
    (Complex.ofReal_ne_zero.mpr (det_weight_ne_zero H d b))
  obtain ⟨i, hi⟩ := exists_repBasisWeights_eq H d a
  exact Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).ne'

end PointJacobian
end CartanDetection
