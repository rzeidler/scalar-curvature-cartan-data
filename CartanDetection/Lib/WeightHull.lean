module
public import CartanDetection.Lib.ConstructionDef
public import CartanDetection.Lib.SupportBounds
public import CartanDetection.Lib.RhoIntegrality
public import CartanDetection.Lib.InvolutionData
public import CartanDetection.Lib.JointWeights
public import CartanDetection.Lib.FullAction

/-! Weight-hull inclusion for the constructed datum: the weights of the full coefficient module lie in the
convex hull of the spin weights of `𝔭`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff TensorProduct Pointwise
namespace CartanDetection
namespace WeightHull

/-! ### Weight bases -/

section Basis
variable {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- A basis of joint eigenvectors of the family `R` with weights in `S`. -/
def HasWB (A : Type) [AddCommGroup A] [Module ℂ A] (R : L → A →ₗ[ℂ] A)
    (S : Set (Module.Dual ℝ L)) : Prop :=
  ∃ (ι : Type) (b : Basis ι ℂ A) (ν : ι → Module.Dual ℝ L),
    (∀ i u, R u (b i) = (Complex.I * (ν i u : ℂ)) • b i) ∧ ∀ i, ν i ∈ S

/-- A joint eigenvector is a multiple of basis vectors of the same weight: its weight is one of
the basis weights. -/
theorem weight_eq_of_basis' {A : Type} [AddCommGroup A] [Module ℂ A] (R : L → A →ₗ[ℂ] A)
    {ι : Type} (b : Basis ι ℂ A) (ν : ι → Module.Dual ℝ L)
    (hb : ∀ i u, R u (b i) = (Complex.I * (ν i u : ℂ)) • b i)
    {θ : Module.Dual ℝ L} {x : A} (hx0 : x ≠ 0)
    (hx : ∀ u, R u x = (Complex.I * (θ u : ℂ)) • x) : ∃ i, θ = ν i := by
  obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra! h
    exact hx0 (b.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  refine ⟨i, LinearMap.ext fun u => ?_⟩
  have hc : (b.coord i).comp (R u) = (Complex.I * (ν i u : ℂ)) • b.coord i := by
    refine b.ext fun j => ?_
    simp only [LinearMap.comp_apply, hb, map_smul, Basis.coord_apply, Basis.repr_self,
      LinearMap.smul_apply, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [Ne.symm h]
  have h1 := LinearMap.congr_fun hc x
  simp only [LinearMap.comp_apply, hx, map_smul, Basis.coord_apply, LinearMap.smul_apply,
    smul_eq_mul] at h1
  have h2 := mul_right_cancel₀ hi h1
  have h3 := mul_left_cancel₀ Complex.I_ne_zero h2
  exact_mod_cast h3

theorem mem_of_hasWB {A : Type} [AddCommGroup A] [Module ℂ A] {R : L → A →ₗ[ℂ] A}
    {S : Set (Module.Dual ℝ L)} (h : HasWB A R S) {θ : Module.Dual ℝ L} {x : A} (hx0 : x ≠ 0)
    (hx : ∀ u, R u x = (Complex.I * (θ u : ℂ)) • x) : θ ∈ S := by
  obtain ⟨ι, b, ν, hb, hS⟩ := h
  obtain ⟨i, rfl⟩ := weight_eq_of_basis' R b ν hb hx0 hx
  exact hS i

theorem hasWB_scalar : HasWB ℂ (fun _ : L => (0 : ℂ →ₗ[ℂ] ℂ)) {0} :=
  ⟨Unit, Basis.singleton Unit ℂ, fun _ => 0, fun _ _ => by simp, fun _ => rfl⟩

theorem hasWB_tensor {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {RA : L → A →ₗ[ℂ] A} {RB : L → B →ₗ[ℂ] B} {S T : Set (Module.Dual ℝ L)}
    (hA : HasWB A RA S) (hB : HasWB B RB T) (R : L → (A ⊗[ℂ] B) →ₗ[ℂ] (A ⊗[ℂ] B))
    (hR : ∀ u a b, R u (a ⊗ₜ b) = RA u a ⊗ₜ b + a ⊗ₜ RB u b) : HasWB (A ⊗[ℂ] B) R (S + T) := by
  obtain ⟨ι, bA, νA, hbA, hSA⟩ := hA
  obtain ⟨κ, bB, νB, hbB, hSB⟩ := hB
  refine ⟨ι × κ, bA.tensorProduct bB, fun p => νA p.1 + νB p.2, fun p u => ?_,
    fun p => Set.add_mem_add (hSA p.1) (hSB p.2)⟩
  rw [Basis.tensorProduct_apply, hR, hbA, hbB, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    ← add_smul]
  congr 1
  simp only [LinearMap.add_apply, Complex.ofReal_add]
  ring

theorem hasWB_sum {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {RA : L → A →ₗ[ℂ] A} {RB : L → B →ₗ[ℂ] B} {S T : Set (Module.Dual ℝ L)}
    (hA : HasWB A RA S) (hB : HasWB B RB T) (R : L → WithLp 2 (A × B) →ₗ[ℂ] WithLp 2 (A × B))
    (hR : ∀ u x, R u x = WithLp.toLp 2 (RA u (WithLp.ofLp x).1, RB u (WithLp.ofLp x).2)) :
    HasWB (WithLp 2 (A × B)) R (S ∪ T) := by
  obtain ⟨ι, bA, νA, hbA, hSA⟩ := hA
  obtain ⟨κ, bB, νB, hbB, hSB⟩ := hB
  refine ⟨ι ⊕ κ, (bA.prod bB).map (WithLp.linearEquiv 2 ℂ (A × B)).symm,
    Sum.elim νA νB, fun p u => ?_, fun p => ?_⟩
  · rcases p with i | j
    · simp only [Basis.map_apply, hR, Basis.prod_apply, Sum.elim_inl]
      apply WithLp.ofLp_injective 2
      ext <;> simp [hbA]
    · simp only [Basis.map_apply, hR, Basis.prod_apply, Sum.elim_inr]
      apply WithLp.ofLp_injective 2
      ext <;> simp [hbB]
  · rcases p with i | j
    · exact Or.inl (hSA i)
    · exact Or.inr (hSB j)

end Basis


/-! ### Differentials of tensor products of operator families -/

section TensorDeriv
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]

/-- `f ↦ f ⊗ 1` as a real continuous linear map. -/
def leftL : (A →L[ℂ] A) →L[ℝ] ((A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B)) :=
  (LinearMap.toContinuousLinearMap
    ({ toFun f := TensorProduct.mapL f 1
       map_add' := fun _ _ => TensorProduct.mapL_add_left ..
       map_smul' := fun _ _ => TensorProduct.mapL_smul_left .. } :
      (A →L[ℂ] A) →ₗ[ℂ] ((A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B)))).restrictScalars ℝ

/-- `g ↦ 1 ⊗ g` as a real continuous linear map. -/
def rightL : (B →L[ℂ] B) →L[ℝ] ((A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B)) :=
  (LinearMap.toContinuousLinearMap
    ({ toFun g := TensorProduct.mapL 1 g
       map_add' := fun _ _ => TensorProduct.mapL_add_right ..
       map_smul' := fun _ _ => TensorProduct.mapL_smul_right .. } :
      (B →L[ℂ] B) →ₗ[ℂ] ((A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B)))).restrictScalars ℝ

omit [FiniteDimensional ℂ B] in
theorem leftL_apply (f : A →L[ℂ] A) : (leftL (B := B) f) = TensorProduct.mapL f 1 := rfl
omit [FiniteDimensional ℂ A] in
theorem rightL_apply (g : B →L[ℂ] B) : (rightL (A := A) g) = TensorProduct.mapL 1 g := rfl

/-- Product rule for `m ↦ F m ⊗ G m` at a point where both families are the identity. -/
theorem hasMFDerivAt_mapL {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {F : M → A →L[ℂ] A} {G : M → B →L[ℂ] B} {x : M}
    {F' : TangentSpace (model E) x →L[ℝ] (A →L[ℂ] A)}
    {G' : TangentSpace (model E) x →L[ℝ] (B →L[ℂ] B)}
    (hF : HasMFDerivAt (model E) 𝓘(ℝ, A →L[ℂ] A) F x F')
    (hG : HasMFDerivAt (model E) 𝓘(ℝ, B →L[ℂ] B) G x G') (hF1 : F x = 1) (hG1 : G x = 1) :
    ∃ T : TangentSpace (model E) x →L[ℝ] ((A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B)),
      HasMFDerivAt (model E) 𝓘(ℝ, (A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B))
        (fun m => TensorProduct.mapL (F m) (G m)) x T ∧
      ∀ v a b, T v (a ⊗ₜ b) = F' v a ⊗ₜ b + a ⊗ₜ G' v b := by
  have hp := (ContinuousLinearMap.hasMFDerivAt (𝕜 := ℝ) (E := A →L[ℂ] A)
    (E' := (A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B)) (x := F x) leftL).comp x hF
  have hq := (ContinuousLinearMap.hasMFDerivAt (𝕜 := ℝ) (E := B →L[ℂ] B)
    (E' := (A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B)) (x := G x) rightL).comp x hG
  have hpq := HasMFDerivAt.mul' (𝕜 := ℝ) (F' := (A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B)) hp hq
  have he : ((leftL (B := B)) ∘ F * (rightL (A := A)) ∘ G) =
      fun m => TensorProduct.mapL (F m) (G m) := by
    funext m
    change TensorProduct.mapL (F m) 1 * TensorProduct.mapL 1 (G m) = _
    rw [← TensorProduct.mapL_mul, mul_one, one_mul]
  rw [he] at hpq
  refine ⟨_, hpq, fun v a b => ?_⟩
  simp only [Function.comp_apply, hF1, hG1, ]
  change ((leftL (B := B) 1 * rightL (A := A) (G' v) : (A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B))) (a ⊗ₜ b) +
    ((leftL (B := B) (F' v) * rightL (A := A) 1 : (A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B))) (a ⊗ₜ b) = _
  rw [leftL_apply, leftL_apply, rightL_apply, rightL_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
    TensorProduct.mapL_tmul, TensorProduct.mapL_tmul, add_comm]
  rfl

end TensorDeriv

/-! ### Weights of the factors -/

section Factors
variable {X : SymmetricSpace} (P : Presentation X)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-- Weights of `T_K` on a representation of `G`. -/
def wtG (ρ : UnitaryRep P.group) : Set (Weight P) :=
  {θ | ∃ x : ρ.V, x ≠ 0 ∧ ∀ u : torusLie P, repD ρ (u : P.group.E) x = (Complex.I * (θ u : ℂ)) • x}

/-- Weights of `T_K` on a module of the covering group. -/
def wtC (W : UnitaryRep (spinCover P).H) : Set (Weight P) :=
  {θ | ∃ x : W.V, x ≠ 0 ∧ ∀ u : torusLie P,
    repD W (coverInverse P (u : P.group.E)) x = (Complex.I * (θ u : ℂ)) • x}

/-- Sums of weights of the factors of a tensor product. -/
def listWt : List (UnitaryRep P.group) → Set (Weight P)
  | [] => {0}
  | r :: rs => wtG P r + listWt rs

theorem hasWB_G (ρ : UnitaryRep P.group) :
    HasWB ρ.V (fun u : torusLie P => (repD ρ (u : P.group.E)).toLinearMap) (wtG P ρ) :=
  ⟨_, repBasis P ρ, repBasisWeights P ρ, fun i u => (repBasisWeights_spec P ρ).1 i u,
    fun i => ⟨_, (repBasis P ρ).ne_zero i, fun u => (repBasisWeights_spec P ρ).1 i u⟩⟩

theorem hasWB_C (W : UnitaryRep (spinCover P).H) :
    HasWB W.V (fun u : torusLie P => (repD W (coverInverse P (u : P.group.E))).toLinearMap)
      (wtC P W) := by
  obtain ⟨b, ν, h⟩ := JointWeights.exists_weight_basis (coverRep P W)
    (fun u v w => repD_skew W _ v w) (coverRep_comm P W)
  exact ⟨_, b, ν, fun i u => h i u, fun i => ⟨_, b.ne_zero i, fun u => h i u⟩⟩

theorem tensor_deriv : ∀ rs : List (UnitaryRep P.group),
    ∃ T : P.group.E →L[ℝ] (tensorSpace rs).Op,
      HasMFDerivAt (model P.group.E) 𝓘(ℝ, (tensorSpace rs).Op)
        (fun g => tensorAction g rs) 1 T ∧
      HasWB (tensorSpace rs).V (fun u : torusLie P => (T u).toLinearMap) (listWt P rs)
  | [] => ⟨0, hasMFDerivAt_const _ _, hasWB_scalar⟩
  | r :: rs => by
    obtain ⟨T, hT, hW⟩ := tensor_deriv rs
    have h₁ := (r.smooth.mdifferentiableAt (by simp) (x := 1)).hasMFDerivAt
    obtain ⟨T', hT', hform⟩ := hasMFDerivAt_mapL h₁ hT (map_one r.act) (tensorAction_one rs)
    refine ⟨T', hT', hasWB_tensor (hasWB_G P r) hW _ fun u a b => ?_⟩
    exact hform (u : P.group.E) a b

theorem full_hasWB (D : CartanDatum P) :
    HasWB (fullSpace D).V (fun u : torusLie P => (infinitesimal D (coverInverse P u)).toLinearMap)
      ((wtC P D.even ∪ wtC P D.odd) + listWt P (List.ofFn D.V)) := by
  obtain ⟨T, hT, hW⟩ := tensor_deriv P (List.ofFn D.V)
  have hq : HasMFDerivAt (model (spinCover P).H.E) (model P.group.E) (spinCover P).q 1
      (coverD P) := by
    have := ((spinCover P).smooth.mdifferentiableAt (by simp) (x := 1)).hasMFDerivAt
    have e : mfderiv (model (spinCover P).H.E) (model P.group.E) (spinCover P).q 1 = coverD P :=
      ContinuousLinearMap.ext fun w => (coverD_apply P w).symm
    rw [← e]; exact this
  have hT1 : HasMFDerivAt (model P.group.E) 𝓘(ℝ, (tensorSpace (List.ofFn D.V)).Op)
      (fun g => tensorAction g (List.ofFn D.V)) ((spinCover P).q 1) T := by
    rw [map_one]; exact hT
  have h₂ := hT1.comp 1 hq
  have h₁ := ((sumRep D.even D.odd).smooth.mdifferentiableAt (by simp) (x := 1)).hasMFDerivAt
  obtain ⟨T', hT', hform⟩ := hasMFDerivAt_mapL h₁ h₂ (map_one _)
    (by simp only [Function.comp_apply, map_one]; exact tensorAction_one _)
  have hinf : infinitesimal D = T' := hT'.mfderiv
  rw [hinf]
  refine hasWB_tensor (hasWB_sum (hasWB_C P D.even) (hasWB_C P D.odd)
    (fun u : torusLie P => (repD (sumRep D.even D.odd) (coverInverse P u)).toLinearMap)
    fun u x => ?_) hW _ fun u a b => ?_
  · exact congrArg (fun f => f x) (repD_sumRep D.even D.odd _)
  · have := hform (coverInverse P (u : P.group.E)) a b
    have e : (T.comp (coverD P)) (coverInverse P (u : P.group.E)) = T u := by
      change T (coverD P (coverInverse P (u : P.group.E))) = T u
      rw [coverD_coverInverse P _ u.2]
    refine this.trans ?_
    congr 2
    exact DFunLike.congr_fun e b

theorem fullWeights_subset (D : CartanDatum P) :
    fullWeights P D ⊆ (wtC P D.even ∪ wtC P D.odd) + listWt P (List.ofFn D.V) := by
  rintro μ ⟨v, hv0, hv⟩
  exact mem_of_hasWB (full_hasWB P D) hv0 fun u =>
    hv u _ ((coverD_apply P _).symm.trans (coverD_coverInverse P _ u.2))

/-! ### Invariance under the reflections of `K` -/

set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite P).toFinset

/-- Invariance of a set of weights under the root reflections of `K`. -/
def ReflInv (S : Set (Weight P)) : Prop :=
  ∀ α : Φ, ∀ ν ∈ S, ν ∘ₗ (rootReflection α).toLinearMap ∈ S

theorem act_inv_act {H : CompactLie} (ρ : UnitaryRep H) (g : H.G) (z : ρ.V) :
    ρ.act g⁻¹ (ρ.act g z) = z := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self]

theorem reflInv_wtG (ρ : UnitaryRep P.group) : ReflInv P (wtG P ρ) := by
  rintro α θ ⟨x, hx0, hx⟩
  obtain ⟨n, -, hn⟩ := exists_rootReflection α
  refine ⟨ρ.act n⁻¹ x, fun h => hx0 ?_, fun u => ?_⟩
  · have := congrArg (ρ.act n) h
    rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self, map_zero] at this
  · have h1 := repD_adG ρ n (u : P.group.E)
    have h2 : adG P.group n (u : P.group.E) = ((rootReflection α u : torusLie P) : P.group.E) :=
      (hn u).symm
    rw [h2] at h1
    have h3 := congrArg (fun f => ρ.act n⁻¹ (f x)) h1
    simp only [mul_apply_eq_comp] at h3
    rw [act_inv_act, hx, map_smul] at h3
    exact h3.symm

theorem reflInv_wtC (W : UnitaryRep (spinCover P).H) : ReflInv P (wtC P W) := by
  rintro α θ ⟨x, hx0, hx⟩
  obtain ⟨n, hσ, hn⟩ := exists_rootReflection α
  obtain ⟨nh, hnh⟩ := ((spinCover P).image n).mpr hσ
  refine ⟨W.act nh⁻¹ x, fun h => hx0 ?_, fun u => ?_⟩
  · have := congrArg (W.act nh) h
    rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self, map_zero] at this
  · have h1 := repD_adG W nh (coverInverse P (u : P.group.E))
    have h2 : adG (spinCover P).H nh (coverInverse P (u : P.group.E)) =
        coverInverse P ((rootReflection α u : torusLie P) : P.group.E) := by
      apply coverD_injective P
      rw [coverD_adG, coverD_coverInverse P _ u.2, coverD_coverInverse P _ (rootReflection α u).2,
        hnh]
      exact (hn u).symm
    rw [h2] at h1
    have h3 := congrArg (fun f => W.act nh⁻¹ (f x)) h1
    simp only [mul_apply_eq_comp] at h3
    rw [act_inv_act, hx, map_smul] at h3
    exact h3.symm

theorem reflInv_union {S T : Set (Weight P)} (hS : ReflInv P S) (hT : ReflInv P T) :
    ReflInv P (S ∪ T) := by
  rintro α ν (h | h)
  · exact Or.inl (hS α ν h)
  · exact Or.inr (hT α ν h)

theorem reflInv_add {S T : Set (Weight P)} (hS : ReflInv P S) (hT : ReflInv P T) :
    ReflInv P (S + T) := by
  rintro α ν ⟨a, ha, b, hb, rfl⟩
  exact ⟨_, hS α a ha, _, hT α b hb, (LinearMap.add_comp _ _ _).symm⟩

theorem reflInv_listWt : ∀ rs : List (UnitaryRep P.group), ReflInv P (listWt P rs)
  | [] => by
    rintro α ν rfl
    exact LinearMap.zero_comp _
  | r :: rs => reflInv_add P (reflInv_wtG P r) (reflInv_listWt rs)

/-! ### Decomposition and ambient weights -/

theorem listWt_sum : ∀ (rs : List (UnitaryRep P.group)), ∀ τ ∈ listWt P rs,
    ∃ t : Fin rs.length → Weight P, (∀ j, t j ∈ wtG P (rs.get j)) ∧ τ = ∑ j, t j
  | [], τ, h => ⟨Fin.elim0, fun j => j.elim0, by rw [h]; simp⟩
  | r :: rs, τ, h => by
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨t, ht, rfl⟩ := listWt_sum rs b hb
    refine ⟨Fin.cons a t, fun j => Fin.cases ha (fun j => ht j) j, ?_⟩
    show a + ∑ j, t j = ∑ j : Fin (rs.length + 1), (Fin.cons a t : Fin (rs.length + 1) → Weight P) j
    rw [Fin.sum_univ_succ]
    simp

theorem exists_ambient (ρ : UnitaryRep P.group) {θ : Weight P} (hθ : θ ∈ wtG P ρ) :
    ∃ ν ∈ CartanDetection.repWeights (ambientTorus P) ρ, ∀ X : torusLie P,
      ν (RhoIntegrality.toAmbient X) = θ X := by
  obtain ⟨x, hx0, hx⟩ := hθ
  let R : subgroupLie P.group (ambientTorus P) →ₗ[ℝ] (ρ.V →L[ℂ] ρ.V) :=
    (repD ρ).toLinearMap.comp (subgroupLie P.group (ambientTorus P)).subtype
  have hc (u u' : subgroupLie P.group (ambientTorus P)) (w : ρ.V) :
      R u (R u' w) = R u' (R u w) := by
    have h0 := InvolutionData.repD_bracket ρ (u : P.group.E) (u' : P.group.E)
    rw [ambientLie_abelian P _ _ u.2 u'.2, map_zero] at h0
    have := DFunLike.congr_fun h0 w
    simp only [zero_apply, sub_apply,
      mul_apply_eq_comp] at this
    exact (sub_eq_zero.mp this.symm)
  obtain ⟨b, μ, hμ⟩ := JointWeights.exists_weight_basis R
    (fun u v w => repD_skew ρ (u : P.group.E) v w) hc
  let inc : torusLie P →ₗ[ℝ] subgroupLie P.group (ambientTorus P) :=
    Submodule.inclusion (torusLie_le_ambient P)
  obtain ⟨k, hk⟩ := weight_eq_of_basis' (fun X : torusLie P => (R (inc X)).toLinearMap) b
    (fun k => μ k ∘ₗ inc) (fun k X => hμ k (inc X)) hx0 (fun X => hx X)
  refine ⟨μ k, ⟨b k, b.ne_zero k, fun u => hμ k u⟩, fun X => ?_⟩
  rw [hk]
  rfl

/-! ### The index split and the bound -/

theorem mem_representativeIndices {n q : ℕ} (c : Fin q ↪ Fin n) (i : Fin n) :
    i ∈ representativeIndices c ↔ i ∉ Set.range c := by
  classical
  unfold representativeIndices
  simp

theorem nodup_representativeIndices {n q : ℕ} (c : Fin q ↪ Fin n) :
    (representativeIndices c).Nodup := by
  unfold representativeIndices
  exact (List.nodup_finRange n).filter _

theorem sum_split {n q : ℕ} (c : Fin q ↪ Fin n) (F : Fin n → ℝ) :
    ∑ i, F i = ∑ j, F (c j) + ∑ a, F ((representativeIndices c).get a) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range c)]
  congr 1
  · have : Finset.univ.filter (· ∈ Set.range c) = Finset.univ.map c := by
      ext i; simp
    rw [this, Finset.sum_map]
  · have : Finset.univ.filter (· ∉ Set.range c) = (representativeIndices c).toFinset := by
      ext i; simp [mem_representativeIndices]
    rw [this, List.sum_toFinset _ (nodup_representativeIndices c)]
    exact (Fin.sum_univ_fun_getElem _ F).symm

theorem bound_core {r q : ℕ} (rep : Fin r → UnitaryRep P.group)
    (reps : List (UnitaryRep P.group)) (hreps : reps = List.ofFn rep) (c : Fin q ↪ Fin reps.length)
    (μa : Fin (representativeIndices c).length → Weight P)
    (hμa : ∀ a, μa a ∈ wtG P (reps.get ((representativeIndices c).get a)))
    (θ : Fin q → Weight P) (hθ : ∀ j, θ j ∈ wtG P (reps.get (c j))) (X : torusLie P) :
    ∃ μ : Fin r → TorusWeight P.group (ambientTorus P),
      (∀ i, μ i ∈ CartanDetection.repWeights (ambientTorus P) (rep i)) ∧
      ∑ a, μa a X + ∑ j, θ j X = ∑ i, μ i (RhoIntegrality.toAmbient X) := by
  classical
  have key : ∀ i : Fin reps.length, ∃ ν ∈ CartanDetection.repWeights (ambientTorus P) (reps.get i),
      (∀ j, c j = i → ν (RhoIntegrality.toAmbient X) = θ j X) ∧
      (∀ a, (representativeIndices c).get a = i → ν (RhoIntegrality.toAmbient X) = μa a X) := by
    intro i
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j₀, rfl⟩ := hi
      obtain ⟨ν, hν, hνX⟩ := exists_ambient P _ (hθ j₀)
      refine ⟨ν, hν, fun j hj => ?_, fun a ha => ?_⟩
      · rw [c.injective hj]; exact hνX X
      · have := (mem_representativeIndices c _).mp (List.get_mem _ a)
        exact absurd ⟨j₀, ha.symm⟩ this
    · obtain ⟨a₀, rfl⟩ := List.mem_iff_get.mp ((mem_representativeIndices c i).mpr hi)
      obtain ⟨ν, hν, hνX⟩ := exists_ambient P _ (hμa a₀)
      refine ⟨ν, hν, fun j hj => absurd ⟨j, hj⟩ hi, fun a ha => ?_⟩
      rw [(nodup_representativeIndices c).get_inj_iff.mp ha]; exact hνX X
  choose μ' hμ' h1 h2 using key
  have hsum := sum_split c (fun i => μ' i (RhoIntegrality.toAmbient X))
  rw [Finset.sum_congr rfl fun j _ => h1 (c j) j rfl,
    Finset.sum_congr rfl fun a _ => h2 _ a rfl] at hsum
  subst hreps
  have hlen : (List.ofFn rep).length = r := List.length_ofFn
  refine ⟨fun k => μ' (Fin.cast hlen.symm k), fun k => ?_, ?_⟩
  · have := hμ' (Fin.cast hlen.symm k)
    rwa [List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self] at this
  · rw [add_comm, ← hsum]
    exact (Fintype.sum_equiv (finCongr hlen) _ _ fun i => rfl)

end Factors

end WeightHull

open WeightHull in
/-- Weight-hull inclusion: the weights of the full coefficient module lie in the convex hull
of the spin weights. -/
theorem coefficient_weight_hull' {X : SymmetricSpace} (P : Presentation X) :
    fullWeights P (construction P).datum ⊆ convexHull ℝ (spinWeights P) := by
  classical
  set C := constructionData P with hC
  let D := C.datum
  refine (fullWeights_subset P D).trans ?_
  refine SupportBounds.subset_convexHull_spinWeights_of_fundamental C.fund _
    (reflInv_add P (reflInv_union P (reflInv_wtC P _) (reflInv_wtC P _)) (reflInv_listWt P _))
    ?_
  rintro ν ⟨θ, hθ, τ, hτ, rfl⟩ Y hY
  -- the coefficient weight
  have hθb : ∃ (μ : Fin (representativeIndices C.orbitComplement).length → Weight P)
      (n : (positiveRootsK_finite P).toFinset → ℕ),
      (∀ a, μ a ∈ wtG P (C.reps.get ((representativeIndices C.orbitComplement).get a))) ∧
      θ = (∑ a, μ a) - rhoK P - ∑ α, n α • (α : Weight P) := by
    have hconv : ∀ W : UnitaryRep (spinCover P).H, θ ∈ wtC P W →
        ∃ x : W.V, x ≠ 0 ∧ ∀ (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P),
          repD W w x = (Complex.I * (θ ⟨coverD P w, hw⟩ : ℂ)) • x := by
      rintro W ⟨x, hx0, hx⟩
      refine ⟨x, hx0, fun w hw => ?_⟩
      have := hx ⟨coverD P w, hw⟩
      rwa [coverInverse_coverD] at this
    rcases hθ with h | h
    · exact C.weight_bound _ (Or.inl rfl) θ (hconv _ h)
    · exact C.weight_bound _ (Or.inr rfl) θ (hconv _ h)
  obtain ⟨μa, n, hμa, rfl⟩ := hθb
  -- the tensor weights
  obtain ⟨t, ht, rfl⟩ := listWt_sum P _ τ hτ
  have hlen : (List.ofFn D.V).length = D.count := List.length_ofFn
  let θj : Fin D.count → Weight P := fun j => t (Fin.cast hlen.symm j)
  have hθj : ∀ j, θj j ∈ wtG P (C.reps.get (C.orbitComplement j)) := by
    intro j
    have := ht (Fin.cast hlen.symm j)
    rw [List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self] at this
    rwa [← C.factors j]
  have htsum : (∑ j, t j) Y = ∑ j, θj j Y := by
    rw [LinearMap.sum_apply]
    exact Fintype.sum_equiv (finCongr hlen) _ _ fun i => rfl
  obtain ⟨μ, hμ, hsum⟩ := bound_core P C.fund.rep C.reps C.reps_eq C.orbitComplement μa hμa θj
    hθj Y
  refine ⟨μ, hμ, ?_⟩
  have hn : 0 ≤ (∑ α, n α • (α : Weight P)) Y := by
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg fun α _ => by
      rw [LinearMap.smul_apply]
      exact nsmul_nonneg (hY α α.2) _
  have hμsum : (∑ a, μa a) Y = ∑ a, μa a Y := by
    rw [LinearMap.sum_apply]
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  rw [htsum, hμsum, ← hsum]
  linarith

end CartanDetection
