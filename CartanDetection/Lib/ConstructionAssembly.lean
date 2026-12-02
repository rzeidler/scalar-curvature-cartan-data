module
public import CartanDetection.Lib.InvolutionData
public import CartanDetection.Lib.CoverModules
public import CartanDetection.Lib.CoverModulePeriods
public import CartanDetection.Lib.RepSums
public import CartanDetection.Lib.WeylNumerators
public import CartanDetection.Lib.FundamentalList
public import CartanDetection.Lib.CharacterExp
public import CartanDetection.Lib.RepDifferential

@[expose] public section
noncomputable section
namespace CartanDetection
namespace ConstructionAssembly
open Manifold TauCeti TauCeti.Lie Module ExpAlgebra Complex
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {X : SymmetricSpace} {P : Presentation X}

set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite P).toFinset
local notation "AT" => AddMonoidAlgebra ℂ (Module.Dual ℝ (torusLie P))

/-! ### Integrality of restricted weights on the coroots of `K` -/

section Sl2
variable (ρ : UnitaryRep P.group)

/-- `dρ` as a map to complex endomorphisms. -/
def rd (x : P.group.E) : Module.End ℂ ρ.V := (repD ρ x).toLinearMap

theorem rd_lie (x y : P.group.E) :
    rd ρ x * rd ρ y - rd ρ y * rd ρ x = rd ρ (groupBracket P.group x y) := by
  have h := homDifferential_bracket P.group ρ.act ρ.smooth x y
  change repD ρ (groupBracket P.group x y) = repD ρ x * repD ρ y - repD ρ y * repD ρ x at h
  simp only [rd, h]
  rfl

theorem rd_smul (r : ℝ) (x : P.group.E) : rd ρ (r • x) = (r : ℂ) • rd ρ x := by
  ext v
  simp [rd, map_smul]

theorem rd_neg (x : P.group.E) : rd ρ (-x) = -rd ρ x := by
  ext v
  simp [rd]

variable (R : RootFrame P) (α : (positiveRootsK_finite P).toFinset)

theorem rdXY : rd ρ (R.x α) * rd ρ (R.y α) - rd ρ (R.y α) * rd ρ (R.x α) =
    rd ρ (weightSharp P α : P.group.E) := by
  rw [rd_lie, R.bracket_x_y_eq]

theorem rdTX (u : torusLie P) :
    rd ρ u * rd ρ (R.x α) - rd ρ (R.x α) * rd ρ u = (((α : Weight P) u : ℝ) : ℂ) • rd ρ (R.y α) := by
  rw [rd_lie, (R.rot α u).1, rd_smul]

theorem rdTY (u : torusLie P) :
    rd ρ u * rd ρ (R.y α) - rd ρ (R.y α) * rd ρ u =
      (-(((α : Weight P) u : ℝ) : ℂ)) • rd ρ (R.x α) := by
  rw [rd_lie, (R.rot α u).2, neg_smul, rd_neg, rd_smul, neg_smul]

/-- The normalised coroot direction. -/
def rN : Module.End ℂ ρ.V := (cR α)⁻¹ • rd ρ (weightSharp P α : P.group.E)
def rE : Module.End ℂ ρ.V := (cR α)⁻¹ • (rd ρ (R.x α) - I • rd ρ (R.y α))
def rF : Module.End ℂ ρ.V := (-1 : ℂ) • (rd ρ (R.x α) + I • rd ρ (R.y α))
def rH : Module.End ℂ ρ.V := (-2 * I) • rN ρ α

theorem rNX : rN ρ α * rd ρ (R.x α) - rd ρ (R.x α) * rN ρ α = rd ρ (R.y α) := by
  rw [rN, smul_mul_assoc, mul_smul_comm]
  have h := rdTX ρ R α (weightSharp P α)
  have hc : (cR α)⁻¹ * cR α = 1 := inv_mul_cancel₀ (cR_ne_zero α)
  change _ = (cR α : ℂ) • _ at h
  linear_combination (norm := module) (cR α)⁻¹ • h + hc • rd ρ (R.y α)

theorem rNY : rN ρ α * rd ρ (R.y α) - rd ρ (R.y α) * rN ρ α = -rd ρ (R.x α) := by
  rw [rN, smul_mul_assoc, mul_smul_comm]
  have h := rdTY ρ R α (weightSharp P α)
  have hc : (cR α)⁻¹ * cR α = 1 := inv_mul_cancel₀ (cR_ne_zero α)
  change _ = (-cR α : ℂ) • _ at h
  linear_combination (norm := module) (cR α)⁻¹ • h - hc • rd ρ (R.x α)

theorem isSl2_rep (h0 : rH ρ α ≠ 0) : IsSl2Triple (rH ρ α) (rE ρ R α) (rF ρ R α) where
  h_ne_zero := h0
  lie_e_f := by
    rw [LieRing.of_associative_ring_bracket, rE, rF, rH, rN]
    have h := rdXY ρ R α
    simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_add, smul_smul, mul_neg, neg_mul]
    linear_combination (norm := module) (-2 * I * (cR α)⁻¹) • h
  lie_h_e_nsmul := by
    rw [LieRing.of_associative_ring_bracket, rE, rH, two_nsmul, ← two_smul ℂ]
    have h2 := rNX ρ R α
    have h3 := rNY ρ R α
    have hI : I * I = -1 := Complex.I_mul_I
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_neg,
      neg_mul]
    linear_combination (norm := module) (-2 * I * (cR α)⁻¹) • h2 -
      (-2 * I * (cR α)⁻¹ * I) • h3 + hI • ((-2 * (cR α)⁻¹) • rd ρ (R.x α))
  lie_h_f_nsmul := by
    rw [LieRing.of_associative_ring_bracket, rF, rH, two_nsmul, ← two_smul ℂ]
    have h2 := rNX ρ R α
    have h3 := rNY ρ R α
    have hI : I * I = -1 := Complex.I_mul_I
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_neg,
      neg_mul]
    linear_combination (norm := module) (2 * I) • h2 + (2 * I * I) • h3 +
      hI • ((-2 : ℂ) • rd ρ (R.x α))

end Sl2

/-- **Integrality.** A weight of a representation of `G` restricted to `Lie(T_K)` takes integer
values on the coroots of `K`. -/
theorem weight_corootK_int (ρ : UnitaryRep P.group) {x : ρ.V} (hx : x ≠ 0) {μ : Weight P}
    (hμ : ∀ u : torusLie P, repD ρ (u : P.group.E) x = (I * (μ u : ℂ)) • x) (α : Φ) :
    ∃ k : ℤ, μ (corootK (α : Weight P)) = k := by
  obtain ⟨R⟩ := exists_rootFrame P
  have hH : rH ρ α x = ((μ (corootK (α : Weight P)) : ℝ) : ℂ) • x := by
    change (-2 * I) • ((cR α)⁻¹ • (repD ρ (weightSharp P α : P.group.E)) x) = _
    rw [hμ, smul_smul, smul_smul, apply_corootK]
    congr 1
    have hc := cR_ne_zero α
    simp only [cR] at hc ⊢
    push_cast
    field_simp
    linear_combination (-(μ (weightSharp P α) : ℂ)) * Complex.I_sq
  by_cases h0 : rH ρ α = 0
  · refine ⟨0, ?_⟩
    rw [h0, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hH
    rcases hH with h | h
    · exact_mod_cast h
    · exact absurd h hx
  · obtain ⟨k, hk⟩ := Sl2Gen.eigenvalue_int (isSl2_rep ρ R α h0) hx hH
    exact ⟨k, by exact_mod_cast hk⟩


/-- Integrality of restricted weights on periods of the exponential of `G`. -/
theorem weight_period_int (ρ : UnitaryRep P.group) {x : ρ.V} (hx : x ≠ 0) {μ : Weight P}
    (hμ : ∀ u : torusLie P, repD ρ (u : P.group.E) x = (I * (μ u : ℂ)) • x) (u : torusLie P)
    (hu : mulInvariantExp (I := model P.group.E) (G := P.group.G) (u : P.group.E) = 1) :
    ∃ m : ℤ, μ u = 2 * Real.pi * m := by
  have he := act_exp_eigen ρ _ x _ (hμ u)
  rw [hu, map_one] at he
  have h4 : Complex.exp (I * (μ u : ℂ)) • x = (1 : ℂ) • x := by
    rw [one_smul]; exact he.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (smul_left_injective ℂ hx h4)
  refine ⟨n, ?_⟩
  have h6 := congrArg Complex.im hn
  simp at h6
  linarith

/-- A strictly dominant weight integral on the coroots of `K` lies above `ρ_K`. -/
theorem sub_rhoK_nat {ν : Weight P} (hν : ν ∈ openChamberK P)
    (hint : ∀ α : Φ, ∃ k : ℤ, ν (corootK (α : Weight P)) = k) (α : Φ) :
    ∃ n : ℕ, (ν - rhoK P) (corootK (α : Weight P)) = n := by
  classical
  have hα : (α : Weight P) ∈ adjointRoots P.group (isotropyTorus P) (sigmaEigenspace P 1) :=
    ((mem_Phi_iff _).mp α.2).1
  have hpos : (⟨α, hα⟩ : RootIdx P) ∈ TauCeti.posRoots (rootPairingK P) (baseK P) := by
    rw [TauCeti.mem_posRoots, baseK_isPos_iff]
    exact (positiveRootsK_finite P).mem_toFinset.mp α.2
  obtain ⟨f, -, hsum⟩ := TauCeti.exists_coroot'_eq_sum_nat_of_mem_posRoots (rootPairingK P)
    (baseK P) hpos
  have hsimple : ∀ j ∈ (baseK P).support, ∃ m : ℕ,
      (rootPairingK P).coroot' j (ν - rhoK P) = m := by
    intro j hj
    have hjpos := (baseK_isPos_iff j).mp ((baseK P).isPos_of_mem_support hj)
    obtain ⟨k, hk⟩ := hint ⟨j, (positiveRootsK_finite P).mem_toFinset.mpr hjpos⟩
    have hgt : 0 < (rootPairingK P).coroot' j ν := by
      have := hν
      rw [openChamberK, RootPairing.mem_openDominantChamber] at this
      exact this j hj
    rw [coroot'_rootPairingK] at hgt
    rw [map_sub, coroot'_rhoK hj, coroot'_rootPairingK, hk]
    rw [hk] at hgt
    have hk1 : 1 ≤ k := by exact_mod_cast hgt
    refine ⟨(k - 1).toNat, ?_⟩
    rw [show ((k - 1).toNat : ℝ) = ((k - 1 : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  choose! m hm using hsimple
  refine ⟨∑ j ∈ (baseK P).support, f j * m j, ?_⟩
  have h := LinearMap.congr_fun hsum (ν - rhoK P)
  rw [coroot'_rootPairingK] at h
  rw [show ((⟨α, hα⟩ : RootIdx P) : Weight P) = α from rfl] at h
  rw [h, LinearMap.sum_apply]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [LinearMap.smul_apply, hm j hj, smul_eq_mul]

/-! ### Supports of formal exponential sums -/

/-- Formal exponential sums supported in a set of weights. -/
def supp (S : Set (Weight P)) : Submodule ℂ AT where
  carrier := {a | ∀ ν, a.coeff ν ≠ 0 → ν ∈ S}
  add_mem' {a b} ha hb ν h := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases h1 : a.coeff ν = 0
    · rw [h1, zero_add] at h; exact hb ν h
    · exact ha ν h1
  zero_mem' ν h := by simp at h
  smul_mem' c a ha ν h := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h
    exact ha ν (right_ne_zero_of_mul h)

theorem mem_supp {S : Set (Weight P)} {a : AT} : a ∈ supp S ↔ ∀ ν, a.coeff ν ≠ 0 → ν ∈ S :=
  Iff.rfl

theorem supp_mono {S T : Set (Weight P)} (h : S ⊆ T) : supp S ≤ supp T :=
  fun _ ha ν hν => h (ha ν hν)

theorem single_mem_supp {S : Set (Weight P)} {μ : Weight P} (hμ : μ ∈ S) (c : ℂ) :
    AddMonoidAlgebra.single μ c ∈ supp S := by
  classical
  intro ν h
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h
  by_cases e : μ = ν
  · exact e ▸ hμ
  · simp [e] at h

theorem mul_mem_supp {S T : Set (Weight P)} {a b : AT} (ha : a ∈ supp S) (hb : b ∈ supp T) :
    a * b ∈ supp (S + T) := by
  classical
  intro ν h
  have hν : ν ∈ (a * b).coeff.support := Finsupp.mem_support_iff.mpr h
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset a b hν)
  exact Set.add_mem_add (ha x (Finsupp.mem_support_iff.mp hx)) (hb y (Finsupp.mem_support_iff.mp hy))

theorem prod_mem_supp {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → AT)
    (W : ι → Set (Weight P)) (hf : ∀ i ∈ s, f i ∈ supp (W i)) :
    ∏ i ∈ s, f i ∈ supp {ν | ∃ μ : ι → Weight P, (∀ i ∈ s, μ i ∈ W i) ∧ ν = ∑ i ∈ s, μ i} := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, AddMonoidAlgebra.one_def]
    refine single_mem_supp ?_ _
    exact ⟨0, by simp, by simp⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have h := mul_mem_supp (hf j (Finset.mem_insert_self j s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine supp_mono ?_ h
    rintro ν ⟨x, hx, y, ⟨μ, hμ, rfl⟩, rfl⟩
    refine ⟨Function.update μ j x, fun i hi => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi'
      · simpa using hx
      · rw [Function.update_of_ne (by rintro rfl; exact hj hi')]
        exact hμ i hi'
    · rw [Finset.sum_insert hj, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi =>
        (Function.update_of_ne (by rintro rfl; exact hj hi) _ _).symm

/-- The support of a determinant lies in the sums of weights taken one from each row. -/
theorem det_mem_supp {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι AT)
    (W : ι → Set (Weight P)) (hM : ∀ a l, M a l ∈ supp (W a)) :
    M.det ∈ supp {ν | ∃ μ : ι → Weight P, (∀ a, μ a ∈ W a) ∧ ν = ∑ a, μ a} := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have h := prod_mem_supp Finset.univ (fun i => M (σ i) i) (fun i => W (σ i))
    (fun i _ => hM _ _)
  refine supp_mono ?_ h
  rintro ν ⟨μ, hμ, rfl⟩
  refine ⟨fun a => μ (σ.symm a), fun a => ?_, ?_⟩
  · have := hμ (σ.symm a) (Finset.mem_univ _)
    rwa [Equiv.apply_symm_apply] at this
  · exact (Equiv.sum_comp σ.symm μ).symm

/-! ### The Jacobian of restricted characters -/

section Jacobian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `(∂_{b_l} χ_a)`. -/
def jac (b : ι → torusLie P) (χ : ι → AT) : Matrix ι ι AT :=
  Matrix.of fun a l => dirDeriv (b l) (χ a)

theorem isAntiK_det_jac (b : Basis ι ℝ (torusLie P)) (ρ : ι → UnitaryRep P.group) :
    IsAntiK (jac b (fun a => fch P (ρ a))).det := fun α => by
  rw [jac, comapDual_det_dirDeriv b (rootReflection α) _
    (fun a => comapDual_rootReflection_fch α (ρ a)), rootReflection_symm, det_rootReflection]
  simp

theorem dirDeriv_fch_mem (ρ : UnitaryRep P.group) (b : torusLie P) :
    dirDeriv b (fch P ρ) ∈ supp (Set.range (repBasisWeights P ρ)) := by
  rw [fch, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [dirDeriv_single]
  exact single_mem_supp (S := Set.range (repBasisWeights P ρ)) ⟨i, rfl⟩ _

/-- The weights in the support of the Jacobian determinant are sums of restricted weights, one
for each row. -/
theorem support_det_jac (b : ι → torusLie P) (ρ : ι → UnitaryRep P.group) {ν : Weight P}
    (hν : (jac b (fun a => fch P (ρ a))).det.coeff ν ≠ 0) :
    ∃ μ : ι → Weight P, (∀ a, ∃ x : (ρ a).V, x ≠ 0 ∧
      ∀ u : torusLie P, repD (ρ a) (u : P.group.E) x = (I * (μ a u : ℂ)) • x) ∧
      ν = ∑ a, μ a := by
  have h := det_mem_supp (jac b fun a => fch P (ρ a))
    (fun a => Set.range (repBasisWeights P (ρ a))) (fun a l => dirDeriv_fch_mem (ρ a) (b l))
  obtain ⟨μ, hμ, rfl⟩ := h ν hν
  refine ⟨μ, fun a => ?_, rfl⟩
  obtain ⟨i, hi⟩ := hμ a
  exact ⟨repBasis P (ρ a) i, (repBasis P (ρ a)).ne_zero i, fun u => by
    rw [← hi]; exact (repBasisWeights_spec P (ρ a)).1 i u⟩

/-- Change of the basis of directions multiplies the Jacobian determinant by a determinant. -/
theorem det_jac_change (b b' : Basis ι ℝ (torusLie P)) (χ : ι → AT) :
    (jac b χ).det = (((b'.toMatrix b).det : ℝ) : ℂ) • (jac b' χ).det := by
  let φ : ℝ →+* AT := (algebraMap ℂ AT).comp (algebraMap ℝ ℂ)
  let N : Matrix ι ι ℝ := b'.toMatrix b
  have hmap : jac b χ = jac b' χ * N.map φ := by
    refine Matrix.ext fun a l => ?_
    have h2 : b l = ∑ m, N m l • b' m := by
      conv_lhs => rw [← b'.sum_repr (b l)]
      rfl
    change dirDeriv (b l) (χ a) = _
    rw [h2, dirDeriv_sum_dir, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    change _ = dirDeriv (b' m) (χ a) * algebraMap ℂ AT (N m l : ℂ)
    rw [Algebra.smul_def, mul_comm]
  have hN : (N.map φ).det = φ N.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [hmap, Matrix.det_mul, hN, Algebra.smul_def, mul_comm]
  rfl

theorem toMatrix_det_ne_zero (b b' : Basis ι ℝ (torusLie P)) : (b'.toMatrix b).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (Basis.toMatrix_mul_toMatrix_flip b' b)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- Integer formal exponential sums. -/
abbrev ψ : AddMonoidAlgebra ℤ (Weight P) →+* AT :=
  AddMonoidAlgebra.mapRingHom (Weight P) (Int.castRingHom ℂ)

/-- Along a basis of periods, the Jacobian is `2πi` times an integer matrix. -/
theorem jac_period (b : Basis ι ℝ (torusLie P))
    (hb : ∀ l, mulInvariantExp (I := model P.group.E) (G := P.group.G)
      ((b l : torusLie P) : P.group.E) = 1) (ρ : ι → UnitaryRep P.group) :
    ∃ Z : Matrix ι ι (AddMonoidAlgebra ℤ (Weight P)),
      jac b (fun a => fch P (ρ a)) = ((2 * Real.pi * I : ℂ)) • (ψ (P := P)).mapMatrix Z := by
  have hm : ∀ a l i, ∃ m : ℤ, repBasisWeights P (ρ a) i (b l) = 2 * Real.pi * m := fun a l i =>
    weight_period_int (ρ a) ((repBasis P (ρ a)).ne_zero i) ((repBasisWeights_spec P (ρ a)).1 i)
      (b l) (hb l)
  choose m hm using hm
  refine ⟨Matrix.of fun a l => ∑ i, AddMonoidAlgebra.single (repBasisWeights P (ρ a) i) (m a l i),
    Matrix.ext fun a l => ?_⟩
  simp only [jac, Matrix.of_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    fch, map_sum, dirDeriv_single, Finset.smul_sum, AddMonoidAlgebra.mapRingHom_single,
    AddMonoidAlgebra.smul_single, eq_intCast, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hm]
  congr 1
  push_cast
  ring

/-- The Jacobian determinant is a nonzero multiple of an integer formal exponential sum. -/
theorem exists_int_det_jac (b : Basis ι ℝ (torusLie P)) (ρ : ι → UnitaryRep P.group) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∃ z : AddMonoidAlgebra ℤ (Weight P),
      (jac b (fun a => fch P (ρ a))).det = κ • ψ z := by
  obtain ⟨b₀, hb₀⟩ := exists_period_basis P
  let b' := b₀.reindex (b₀.indexEquiv b)
  have hb' : ∀ l, mulInvariantExp (I := model P.group.E) (G := P.group.G)
      ((b' l : torusLie P) : P.group.E) = 1 := fun l => by
    simp only [b', Basis.reindex_apply]
    exact hb₀ _
  obtain ⟨Z, hZ⟩ := jac_period b' hb' ρ
  refine ⟨(((b'.toMatrix b).det : ℝ) : ℂ) * (2 * Real.pi * I) ^ Fintype.card ι,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (toMatrix_det_ne_zero b b'))
      (pow_ne_zero _ (by simp [Real.pi_ne_zero])), Z.det, ?_⟩
  rw [det_jac_change b b', hZ, Matrix.det_smul_of_tower, ← RingHom.map_det, smul_smul]

end Jacobian

/-! ### Modules of the covering group -/

/-- A torus weight of a module of the cover with a basis of weight vectors is one of the basis
weights. -/
theorem weight_eq_of_basis (ρ : UnitaryRep (spinCover P).H) {ι : Type*} [Fintype ι]
    (B : Basis ι ℂ ρ.V) (ν : ι → Weight P)
    (hB : ∀ i (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P),
      repD ρ w (B i) = (I * (ν i ⟨coverD P w, hw⟩ : ℂ)) • B i)
    {θ : Weight P} {x : ρ.V} (hx0 : x ≠ 0)
    (hx : ∀ (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P),
      repD ρ w x = (I * (θ ⟨coverD P w, hw⟩ : ℂ)) • x) : ∃ i, θ = ν i := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, B.repr x i ≠ 0 := by
    by_contra! h
    exact hx0 (B.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  refine ⟨i, LinearMap.ext fun u => ?_⟩
  have hu := coverD_coverInverse P (u : P.group.E) u.2
  have hw : coverD P (coverInverse P (u : P.group.E)) ∈ torusLie P := hu.symm ▸ u.2
  have hu' : (⟨coverD P (coverInverse P (u : P.group.E)), hw⟩ : torusLie P) = u :=
    Subtype.ext hu
  set w := coverInverse P (u : P.group.E)
  have h1 : repD ρ w x = ∑ j, (B.repr x j * (I * (ν j ⟨coverD P w, hw⟩ : ℂ))) • B j := by
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hB j w hw, smul_smul]
  have h2 := congrArg (fun y => B.repr y i) ((hx w hw).symm.trans h1)
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.repr_sum_self] at h2
  rw [hu'] at h2
  have h3 : (I * (θ u : ℂ)) = I * (ν i u : ℂ) := by
    have := mul_right_cancel₀ hi (h2.trans (mul_comm _ _))
    exact this
  have h4 := mul_left_cancel₀ Complex.I_ne_zero h3
  exact_mod_cast h4

/-- **Representations of the cover with prescribed character.** -/
theorem exists_cover_rep (ν₀ : Weight P) (hν₀ : ν₀ ∈ openChamberK P)
    (hint : ∀ α : Φ, ∃ n : ℕ, (ν₀ - rhoK P) (corootK (α : Weight P)) = n)
    (hper : ∀ u : torusLie P, mulInvariantExp (I := model P.group.E) (G := P.group.G)
      (u : P.group.E) = 1 → ∃ m : ℤ, ν₀ u = 2 * Real.pi * m) :
    ∃ (ρ : UnitaryRep (spinCover P).H) (ch : AT), ρ.act (spinCover P).z = -1 ∧
      weylElt P * ch = weylNum ν₀ ∧
      (∀ (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P),
        lieCharacter ρ w = expEval ch ⟨coverD P w, hw⟩) ∧
      ∀ θ : Weight P, (∃ x : ρ.V, x ≠ 0 ∧ ∀ (w : (spinCover P).H.E)
        (hw : coverD P w ∈ torusLie P), repD ρ w x = (I * (θ ⟨coverD P w, hw⟩ : ℂ)) • x) →
        ∃ n : Φ → ℕ, θ = (ν₀ - rhoK P) - ∑ α, n α • (α : Weight P) := by
  classical
  obtain ⟨V, _, _, _, d, ι, _, v, ν, hbr, hv, hν, hirr, hW⟩ :=
    CoverModules.exists_cover_module P ν₀ hν₀ hint
  choose n hn using hν
  obtain ⟨ρ, hz, e, he⟩ := CoverModulePeriods.integrate_module v d hbr ν hv ν₀ hper n hn hirr
  have hB : ∀ i (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P),
      repD ρ w ((v.map e) i) = (I * (ν i ⟨coverD P w, hw⟩ : ℂ)) • (v.map e) i := by
    intro i w hw
    rw [Basis.map_apply, he, hv i w hw, map_smul]
  refine ⟨ρ, ∑ i, AddMonoidAlgebra.single (ν i) (1 : ℂ), hz, hW, fun w hw => ?_,
    fun θ ⟨x, hx0, hx⟩ => ?_⟩
  · rw [lieCharacter_eq_sum ρ (v.map e) _ w (hB · w hw), expEval_sum_single]
  · obtain ⟨i, rfl⟩ := weight_eq_of_basis ρ (v.map e) ν hB hx0 hx
    exact ⟨n i, hn i⟩

/-- A torus weight of a finite orthogonal sum is a weight of one of the summands. -/
theorem weight_listSum {H : CompactLie} (p : H.E → Prop) (f : ∀ w, p w → ℂ) :
    ∀ (rs : List (UnitaryRep H)) (x : (listSum rs).V), x ≠ 0 →
      (∀ w (hw : p w), repD (listSum rs) w x = f w hw • x) →
      ∃ r ∈ rs, ∃ y : r.V, y ≠ 0 ∧ ∀ w (hw : p w), repD r w y = f w hw • y
  | [], x, hx0, _ => by
    have : Subsingleton (listSum ([] : List (UnitaryRep H))).V :=
      inferInstanceAs (Subsingleton (zeroRep H).V)
    exact absurd (Subsingleton.elim x 0) hx0
  | r :: rs, x, hx0, hx => by
    have hx' : ∀ w (hw : p w), repD r w (WithLp.ofLp x).1 = f w hw • (WithLp.ofLp x).1 ∧
        repD (listSum rs) w (WithLp.ofLp x).2 = f w hw • (WithLp.ofLp x).2 := by
      intro w hw
      have h := hx w hw
      change repD (sumRep r (listSum rs)) w x = _ at h
      rw [repD_sumRep] at h
      exact ⟨congrArg (fun z => (WithLp.ofLp (z : WithLp 2 (r.V × (listSum rs).V))).1) h,
        congrArg (fun z => (WithLp.ofLp (z : WithLp 2 (r.V × (listSum rs).V))).2) h⟩
    by_cases h1 : (WithLp.ofLp x).1 = 0
    · have h2 : (WithLp.ofLp x).2 ≠ 0 := by
        intro h2
        apply hx0
        have e : WithLp.ofLp x = WithLp.ofLp (0 : WithLp 2 (r.V × (listSum rs).V)) :=
          Prod.ext h1 h2
        exact congrArg (WithLp.toLp 2) e
      obtain ⟨r', hr', y, hy0, hy⟩ := weight_listSum p f rs _ h2 fun w hw => (hx' w hw).2
      exact ⟨r', List.mem_cons_of_mem r hr', y, hy0, hy⟩
    · exact ⟨r, List.mem_cons_self, _, h1, fun w hw => (hx' w hw).1⟩

theorem weight_multiSum {H : CompactLie} (p : H.E → Prop) (f : ∀ w, p w → ℂ) {κ : Type*}
    [Fintype κ] (ρ : κ → UnitaryRep H) (m : κ → ℕ) (x : (multiSum ρ m).V) (hx0 : x ≠ 0)
    (hx : ∀ w (hw : p w), repD (multiSum ρ m) w x = f w hw • x) :
    ∃ i, ∃ y : (ρ i).V, y ≠ 0 ∧ ∀ w (hw : p w), repD (ρ i) w y = f w hw • y := by
  obtain ⟨r, hr, y, hy0, hy⟩ := weight_listSum p f _ x hx0 hx
  simp only [List.mem_flatMap, List.mem_replicate] at hr
  obtain ⟨i, -, -, rfl⟩ := hr
  exact ⟨i, y, hy0, hy⟩

end ConstructionAssembly

/-! ### The constructed datum -/

section Assembly
open Manifold TauCeti TauCeti.Lie Module ExpAlgebra ConstructionAssembly

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-- A construction of the Cartan datum together with the fundamental datum it is built from and the
bound on the torus weights of `W⁰` and `W¹` needed for the weight-hull inclusion: every such weight is
`ν - ρ_K - ∑ n_α α` with `n_α ∈ ℕ` and `ν` a sum of restricted weights of the representations
`ρ_{j_a}` at the orbit representatives. -/
structure ConstructionData {X : SymmetricSpace} (P : Presentation X) extends Construction P where
  fund : FundamentalData P.group (ambientTorus P) (ambientChamberPoint P)
  reps_eq : reps = List.ofFn fund.rep
  weight_bound : ∀ W : UnitaryRep (spinCover P).H, (W = datum.even ∨ W = datum.odd) →
    ∀ θ : Weight P, (∃ x : W.V, x ≠ 0 ∧ ∀ (w : (spinCover P).H.E)
      (hw : coverD P w ∈ torusLie P), repD W w x = (Complex.I * (θ ⟨coverD P w, hw⟩ : ℂ)) • x) →
    ∃ (μ : Fin (representativeIndices orbitComplement).length → Weight P)
      (n : (positiveRootsK_finite P).toFinset → ℕ),
      (∀ a, ∃ x : (reps.get ((representativeIndices orbitComplement).get a)).V, x ≠ 0 ∧
        ∀ u : torusLie P, repD (reps.get ((representativeIndices orbitComplement).get a))
          (u : P.group.E) x = (Complex.I * (μ a u : ℂ)) • x) ∧
      θ = (∑ a, μ a) - rhoK P - ∑ α, n α • (α : Weight P)

/-- **Existence of the constructed Cartan datum**, with the weight bound. -/
theorem exists_construction {X : SymmetricSpace} (P : Presentation X) :
    Nonempty (ConstructionData P) := by
  classical
  obtain ⟨d⟩ := exists_fundamentalData P
  obtain ⟨τ, q, c, hτ, hswap, hmem, hrank⟩ := InvolutionData.exists_involutionData P d
  let reps := List.ofFn d.rep
  let ρa : Fin (representativeIndices c).length → UnitaryRep P.group :=
    fun a => reps.get ((representativeIndices c).get a)
  let b : Basis (Fin (representativeIndices c).length) ℝ (torusLie P) :=
    (Module.finBasis ℝ (torusLie P)).reindex (finCongr hrank).symm
  set J := (jac b (fun a => fch P (ρa a))).det with hJdef
  have hJ : IsAntiK J := isAntiK_det_jac b ρa
  obtain ⟨κ, hκ, z, hJz⟩ := exists_int_det_jac b ρa
  set D := J.coeff.support.filter (· ∈ openChamberK P) with hD
  have hcoeff : ∀ ν, J.coeff ν = κ * (z.coeff ν : ℂ) := fun ν => by
    rw [hJdef, hJz, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      AddMonoidAlgebra.coeff_mapRingHom]
    rfl
  have hdata : ∀ ν : D, ∃ μ : Fin (representativeIndices c).length → Weight P,
      (∀ a, ∃ x : (ρa a).V, x ≠ 0 ∧ ∀ u : torusLie P,
        repD (ρa a) (u : P.group.E) x = (Complex.I * (μ a u : ℂ)) • x) ∧
      (ν : Weight P) = ∑ a, μ a ∧
      ∃ (ρ : UnitaryRep (spinCover P).H) (ch : AddMonoidAlgebra ℂ (Module.Dual ℝ (torusLie P))),
        ρ.act (spinCover P).z = -1 ∧ weylElt P * ch = weylNum ν ∧
        (∀ (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P),
          lieCharacter ρ w = expEval ch ⟨coverD P w, hw⟩) ∧
        ∀ θ : Weight P, (∃ x : ρ.V, x ≠ 0 ∧ ∀ (w : (spinCover P).H.E)
          (hw : coverD P w ∈ torusLie P),
            repD ρ w x = (Complex.I * (θ ⟨coverD P w, hw⟩ : ℂ)) • x) →
          ∃ n : (positiveRootsK_finite P).toFinset → ℕ,
            θ = ((ν : Weight P) - rhoK P) - ∑ α, n α • (α : Weight P) := by
    intro ν
    have hν := Finset.mem_filter.mp ν.2
    obtain ⟨μ, hμ, hsum⟩ := support_det_jac b ρa (Finsupp.mem_support_iff.mp hν.1)
    choose x hx0 hx using hμ
    have hint : ∀ α : (positiveRootsK_finite P).toFinset,
        ∃ k : ℤ, (ν : Weight P) (corootK (α : Weight P)) = k := by
      intro α
      choose k hk using fun a => weight_corootK_int (ρa a) (hx0 a) (hx a) α
      refine ⟨∑ a, k a, ?_⟩
      rw [hsum, LinearMap.sum_apply]
      push_cast
      exact Finset.sum_congr rfl fun a _ => hk a
    have hper : ∀ u : torusLie P, mulInvariantExp (I := model P.group.E) (G := P.group.G)
        (u : P.group.E) = 1 → ∃ m : ℤ, (ν : Weight P) u = 2 * Real.pi * m := by
      intro u hu
      choose k hk using fun a => weight_period_int (ρa a) (hx0 a) (hx a) u hu
      refine ⟨∑ a, k a, ?_⟩
      rw [hsum, LinearMap.sum_apply]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => hk a
    exact ⟨μ, fun a => ⟨x a, hx0 a, hx a⟩, hsum,
      exists_cover_rep (ν : Weight P) hν.2 (sub_rhoK_nat hν.2 hint) hper⟩
  choose μ hμ hsum ρν ch hz hW hχ hwt using hdata
  let zν : D → ℤ := fun ν => z.coeff ν
  let even := multiSum ρν (fun ν => (zν ν).toNat)
  let odd := multiSum ρν (fun ν => (-zν ν).toNat)
  refine ⟨{
    reps := reps
    fundamental := d.isOrderedFundamental_presentation P
    datum :=
      { even := even
        odd := odd
        evenSign := multiSum_act_eq_neg_one _ _ hz
        oddSign := multiSum_act_eq_neg_one _ _ hz
        count := q
        V := fun j => reps.get (c j)
        nonzero := fun j => ?_ }
    orbitComplement := c
    factors := fun j => rfl
    orbitRank := hrank
    swap := τ
    swap_involutive := hτ
    swap_equiv := hswap
    mem_complement := hmem
    character_identity := ?_
    fund := d
    reps_eq := rfl
    weight_bound := ?_ }⟩
  · have key : reps.get (c j) = d.rep (Fin.cast List.length_ofFn (c j)) := by
      show (List.ofFn d.rep).get (c j) = _
      rw [List.get_ofFn]
    change Nontrivial (reps.get (c j)).V
    rw [key]
    exact nontrivial_of_ne _ _ (d.vector_ne _)
  · refine ⟨κ⁻¹, inv_ne_zero hκ, fun w hw => ?_⟩
    set u : torusLie P := ⟨coverD P w, hw⟩
    have hR : (Matrix.of fun (a l : Fin (representativeIndices c).length) =>
        characterDerivative (reps.get ((representativeIndices c).get a))
          (Module.finBasis ℝ (torusLie P) (l.cast hrank) : P.group.E) (coverD P w)).det =
        expEval J u := by
      rw [hJdef, ← evalHom_apply P u, RingHom.map_det]
      congr 1
      refine Matrix.ext fun a l => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, evalHom_apply, jac, Matrix.of_apply,
        Matrix.of_apply, expEval_dirDeriv_fch]
      simp only [b, Basis.reindex_apply]
      rfl
    have hL : lieCharacter even w - lieCharacter odd w =
        ∑ ν : D, (zν ν : ℂ) * expEval (ch ν) u := by
      rw [lieCharacter_multiSum, lieCharacter_multiSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hχ ν w hw, ← sub_mul]
      congr 1
      exact_mod_cast Int.toNat_sub_toNat_neg (zν ν)
    have hE : expEval J u = ∑ ν ∈ D, J.coeff ν * expEval (weylNum ν) u := by
      conv_lhs => rw [hJ.eq_sum_weylNum]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hR, hE, hL, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hcoeff, ← expEval_weylElt, ← hW ν, map_mul, Pi.mul_apply]
    field_simp
    simp only [zν]
    ring
  · intro W hW θ ⟨x, hx0, hx⟩
    have key : ∀ m : D → ℕ, W = multiSum ρν m → ∃ (μ' : Fin (representativeIndices c).length →
        Weight P) (n : (positiveRootsK_finite P).toFinset → ℕ),
        (∀ a, ∃ x : (ρa a).V, x ≠ 0 ∧ ∀ u : torusLie P,
          repD (ρa a) (u : P.group.E) x = (Complex.I * (μ' a u : ℂ)) • x) ∧
        θ = (∑ a, μ' a) - rhoK P - ∑ α, n α • (α : Weight P) := by
      rintro m rfl
      obtain ⟨ν, y, hy0, hy⟩ := weight_multiSum (fun w => coverD P w ∈ torusLie P)
        (fun w hw => Complex.I * (θ ⟨coverD P w, hw⟩ : ℂ)) ρν m x hx0 hx
      obtain ⟨n, hn⟩ := hwt ν θ ⟨y, hy0, hy⟩
      exact ⟨μ ν, n, hμ ν, by rw [hn, hsum ν]⟩
    rcases hW with h | h
    · exact key _ h
    · exact key _ h

end Assembly
end CartanDetection
