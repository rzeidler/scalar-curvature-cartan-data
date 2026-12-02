module
public import CartanDetection.Lib.FormAlgebraExtras
public import CartanDetection.Lib.TransgressionOdd
public import CartanDetection.Lib.ChernWeil

/-! Forms with values in a simultaneously diagonalized family of endomorphisms. For a family of
orthogonal idempotents `E i` of trace one summing to the identity, `(s i) ↦ ∑ i, s i · E i` is a
ring homomorphism from tuples of scalar forms to endomorphism valued forms, compatible with the
differential, and the trace becomes the sum of the entries. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### Constant endomorphisms -/

variable (I M) in
/-- A constant endomorphism as a gauge transformation. -/
def constMap (X : V →L[ℂ] V) : EndMap I M V := ⟨fun _ => X, contMDiff_const⟩

variable (I M) in
/-- A constant endomorphism in the total ring. -/
abbrev constElt (X : V →L[ℂ] V) : FormAlg I M V := gaugeElt (constMap I M X)

theorem constElt_mul (X Y : V →L[ℂ] V) :
    constElt I M X * constElt I M Y = constElt I M (X * Y) :=
  (gaugeElt_mul_gaugeElt _ _).trans (gaugeElt_congr fun _ => rfl)

theorem constElt_one : constElt I M (1 : V →L[ℂ] V) = 1 := gaugeElt_of_one _ fun _ => rfl

theorem ofFunction_const (X : V →L[ℂ] V) :
    SmoothForm.ofFunction (constMap I M X) =
      SmoothForm.mapCoeff ((ContinuousLinearMap.mul ℝ (V →L[ℂ] V)).flip X) oneForm := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [ofFunction_apply', mapCoeff_apply', oneForm_apply]
  exact (one_mul X).symm

/-- The coefficient map `X ↦ constElt X` is additive. -/
def constHom : (V →L[ℂ] V) →+ FormAlg I M V where
  toFun X := constElt I M X
  map_zero' := gaugeElt_of_zero _ fun _ => rfl
  map_add' X Y := by
    have h := gaugeElt_sub (constMap I M (X + Y)) (constMap I M Y) (constMap I M X)
      (fun _ => (add_sub_cancel_right X Y).symm)
    exact eq_add_of_sub_eq h.symm

theorem constHom_apply (X : V →L[ℂ] V) : constHom (I := I) (M := M) X = constElt I M X := rfl

theorem constElt_sum {ι : Type*} (s : Finset ι) (X : ι → V →L[ℂ] V) :
    constElt I M (∑ i ∈ s, X i) = ∑ i ∈ s, constElt I M (X i) :=
  map_sum (constHom (I := I) (M := M)) X s

theorem dAlg_constElt (X : V →L[ℂ] V) : dAlg (constElt I M X) = 0 := by
  change dAlg (hom 0 (SmoothForm.ofFunction (constMap I M X))) = 0
  rw [dAlg_hom, ofFunction_const, SmoothForm.mextDerivₗ_mapCoeff, mextDeriv_oneForm]
  exact (congrArg (hom 1) (LinearMap.map_zero _)).trans (hom_zero 1)

/-! ### Scalar forms -/

/-- The scalar endomorphisms: `End ℂ → End V`, `a ↦ a(1) · 1`. -/
def scalarCoeff : (ℂ →L[ℂ] ℂ) →L[ℝ] (V →L[ℂ] V) :=
  ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (1 : V →L[ℂ] V)).restrictScalars ℝ).comp
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ)

theorem scalarCoeff_apply (a : ℂ →L[ℂ] ℂ) :
    scalarCoeff (V := V) a = (a 1) • (1 : V →L[ℂ] V) := rfl

theorem scalarCoeff_mul (a b : ℂ →L[ℂ] ℂ) :
    scalarCoeff (V := V) a * scalarCoeff b = scalarCoeff (a * b) := by
  rw [scalarCoeff_apply, scalarCoeff_apply, scalarCoeff_apply, smul_mul_smul_comm, mul_one]
  congr 1
  change a 1 * b 1 = a (b 1)
  have : b 1 = b 1 • (1 : ℂ) := by simp
  rw [this, map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

theorem scalarCoeff_one : scalarCoeff (V := V) 1 = 1 := by
  rw [scalarCoeff_apply]
  exact one_smul _ _

variable (I M V) in
/-- Scalar forms as endomorphism valued forms. -/
abbrev scal : FormAlg I M ℂ →+* FormAlg I M V :=
  mapAlg scalarCoeff scalarCoeff_mul scalarCoeff_one

theorem scal_hom_constElt_comm (k : ℕ) (φ : SmoothForm I M (ℂ →L[ℂ] ℂ) k) (X : V →L[ℂ] V) :
    scal I M V (hom k φ) * constElt I M X = constElt I M X * scal I M V (hom k φ) := by
  change mapAlg scalarCoeff scalarCoeff_mul scalarCoeff_one (hom k φ) *
    hom 0 (SmoothForm.ofFunction (constMap I M X)) = hom 0 _ * mapAlg _ _ _ (hom k φ)
  rw [mapAlg_hom]
  exact hom_comm_of_commute (by simp) _ _ fun x v w => by
    rw [mapCoeff_apply', ofFunction_apply', scalarCoeff_apply]
    change _ • (1 : V →L[ℂ] V) * X = X * _ • (1 : V →L[ℂ] V)
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem scal_constElt_comm (s : FormAlg I M ℂ) (X : V →L[ℂ] V) :
    scal I M V s * constElt I M X = constElt I M X * scal I M V s := by
  induction s using DirectSum.induction_on with
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  | of k φ => exact scal_hom_constElt_comm k φ X

theorem trC_scalar (a : ℂ →L[ℂ] ℂ) : trC a = a 1 := by
  have h : a = (a 1) • (1 : ℂ →L[ℂ] ℂ) := by
    refine ContinuousLinearMap.ext_ring ?_
    simp
  rw [trC_apply]
  conv_lhs => rw [h]
  simp

theorem trC_scalarCoeff_mul (a : ℂ →L[ℂ] ℂ) (X : V →L[ℂ] V) :
    trC (scalarCoeff a * X) = a 1 * trC X := by
  rw [scalarCoeff_apply, smul_mul_assoc, one_mul, trC_apply, trC_apply]
  simp

theorem trAlg_scal_hom_mul_constElt (k : ℕ) (φ : SmoothForm I M (ℂ →L[ℂ] ℂ) k)
    (X : V →L[ℂ] V) (hX : trC X = 1) :
    trAlg (scal I M V (hom k φ) * constElt I M X) = trAlg (hom k φ) := by
  change trAlg (mapAlg scalarCoeff scalarCoeff_mul scalarCoeff_one (hom k φ) *
    hom 0 (SmoothForm.ofFunction (constMap I M X))) = trAlg (hom k φ)
  rw [mapAlg_hom, hom_mul_hom, trAlg_hom, trAlg_hom]
  refine DirectSum.of_eq_of_gradedMonoid_eq (Sim.gmk_eq (Sim.symm ?_))
  refine Sim.of_apply (rfl : k = k + 0) fun x v => ?_
  rw [mapCoeff_apply', SmoothForm.wedgeWith_apply_zero_right, mapCoeff_apply', mulR_apply,
    mapCoeff_apply', ofFunction_apply']
  change trC (scalarCoeff _ * X) = trC _
  rw [trC_scalarCoeff_mul, hX, mul_one, trC_scalar]
  rfl

/-- The trace of a scalar form times a constant endomorphism of trace one. -/
theorem trAlg_scal_mul_constElt (s : FormAlg I M ℂ) (X : V →L[ℂ] V) (hX : trC X = 1) :
    trAlg (scal I M V s * constElt I M X) = trAlg s := by
  induction s using DirectSum.induction_on with
  | zero => rw [map_zero, zero_mul, map_zero, map_zero]
  | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, map_add]
  | of k φ => exact trAlg_scal_hom_mul_constElt k φ X hX

/-! ### The diagonal embedding -/

section Diagonal
variable {n : ℕ} (P : Fin n → V →L[ℂ] V)
  (hP : ∀ i j, P i * P j = if i = j then P i else 0) (hsum : ∑ i, P i = 1)

variable (I M) in
/-- `(s i) ↦ ∑ i, s i · P i`. -/
def diag (s : Fin n → FormAlg I M ℂ) : FormAlg I M V :=
  ∑ i, scal I M V (s i) * constElt I M (P i)

theorem diag_add (s s' : Fin n → FormAlg I M ℂ) :
    diag I M P (s + s') = diag I M P s + diag I M P s' := by
  simp only [diag, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem diag_zero : diag I M P (0 : Fin n → FormAlg I M ℂ) = 0 := by
  simp only [diag, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]

include hsum in
theorem diag_one : diag I M P (1 : Fin n → FormAlg I M ℂ) = 1 := by
  simp only [diag, Pi.one_apply, map_one, one_mul]
  rw [← constElt_sum, hsum, constElt_one]

include hP in
theorem diag_mul (s s' : Fin n → FormAlg I M ℂ) :
    diag I M P (s * s') = diag I M P s * diag I M P s' := by
  have h (i j : Fin n) : scal I M V (s i) * constElt I M (P i) *
      (scal I M V (s' j) * constElt I M (P j)) =
      if i = j then scal I M V (s i * s' i) * constElt I M (P i) else 0 := by
    calc scal I M V (s i) * constElt I M (P i) * (scal I M V (s' j) * constElt I M (P j))
        = scal I M V (s i) * (constElt I M (P i) * scal I M V (s' j)) * constElt I M (P j) := by
          simp only [mul_assoc]
      _ = scal I M V (s i) * scal I M V (s' j) * (constElt I M (P i) * constElt I M (P j)) := by
          rw [← scal_constElt_comm]; simp only [mul_assoc]
      _ = _ := by
          rw [constElt_mul, hP]
          split_ifs with hij
          · rw [hij, map_mul]
          · exact (congrArg _ (gaugeElt_of_zero _ fun _ => rfl)).trans (mul_zero _)
  rw [diag, diag, diag, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun j _ => h i j, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rfl

include hP hsum in
/-- The diagonal embedding as a ring homomorphism. -/
def diagHom : (Fin n → FormAlg I M ℂ) →+* FormAlg I M V where
  toFun := diag I M P
  map_one' := diag_one P hsum
  map_mul' := diag_mul P hP
  map_zero' := diag_zero P
  map_add' := diag_add P

theorem dAlg_diag (s : Fin n → FormAlg I M ℂ) :
    dAlg (diag I M P s) = diag I M P (fun i => dAlg (s i)) := by
  have hd := isGradedDerivation (I := I) (M := M) (V := V)
  simp only [diag, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd.leibniz, dAlg_constElt, mul_zero, add_zero, mapAlg_dAlg]

theorem trAlg_diag (htr : ∀ i, trC (P i) = 1) (s : Fin n → FormAlg I M ℂ) :
    trAlg (diag I M P s) = ∑ i, trAlg (s i) := by
  simp only [diag, map_sum]
  exact Finset.sum_congr rfl fun i _ => trAlg_scal_mul_constElt (s i) (P i) (htr i)

include hP hsum in
theorem curv_diag (s : Fin n → FormAlg I M ℂ) :
    GradedDifferential.curv dAlg (diag I M P s) =
      diag I M P (fun i => GradedDifferential.curv dAlg (s i)) := by
  rw [GradedDifferential.curv, dAlg_diag, ← diag_mul P hP, ← diag_add]
  rfl

include hP hsum in
theorem diag_pow (s : Fin n → FormAlg I M ℂ) (k : ℕ) :
    diag I M P s ^ k = diag I M P (fun i => s i ^ k) :=
  ((diagHom (I := I) (M := M) P hP hsum).map_pow s k).symm

theorem sum_mapCoeff_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} (t : Finset ι) (L : ι → F →L[ℝ] G)
    {k : ℕ} (τ : SmoothForm I M F k) (x : M) (v : Fin k → TangentSpace I x) :
    (∑ i ∈ t, SmoothForm.mapCoeff (L i) τ).1 x v = ∑ i ∈ t, L i (τ.1 x v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, ← mapCoeff_apply' (L a) τ x v]
    rfl

/-- A form with values in the span of the `P i` is the diagonal embedding of its coefficient
forms. -/
theorem hom_mapCoeff_eq_diag {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (τ : SmoothForm I M F k) (L : F →L[ℝ] (V →L[ℂ] V)) (c : Fin n → F →L[ℝ] (ℂ →L[ℂ] ℂ))
    (hL : ∀ x, L x = ∑ i, (c i x 1) • P i) :
    hom k (SmoothForm.mapCoeff L τ) =
      diag I M P (fun i => hom k (SmoothForm.mapCoeff (c i) τ)) := by
  let Li (i : Fin n) : F →L[ℝ] (V →L[ℂ] V) :=
    ((ContinuousLinearMap.mul ℝ (V →L[ℂ] V)).flip (P i)).comp (scalarCoeff.comp (c i))
  have hLi (i : Fin n) (x : F) : Li i x = (c i x 1) • P i := by
    change scalarCoeff (c i x) * P i = _
    rw [scalarCoeff_apply, smul_mul_assoc, one_mul]
  have h1 (i : Fin n) : scal I M V (hom k (SmoothForm.mapCoeff (c i) τ)) * constElt I M (P i) =
      hom k (SmoothForm.mapCoeff (Li i) τ) := by
    change mapAlg scalarCoeff scalarCoeff_mul scalarCoeff_one (hom k _) *
      hom 0 (SmoothForm.ofFunction (constMap I M (P i))) = _
    rw [mapAlg_hom, hom_mul_hom]
    refine hom_eq_of_sim (Sim.symm (Sim.of_apply (rfl : k = k + 0) fun x v => ?_))
    rw [SmoothForm.wedgeWith_apply_zero_right, mapCoeff_apply', mapCoeff_apply', mapCoeff_apply',
      ofFunction_apply', mulR_apply]
    rfl
  rw [diag, Finset.sum_congr rfl fun i _ => h1 i]
  have h2 : SmoothForm.mapCoeff L τ = ∑ i, SmoothForm.mapCoeff (Li i) τ := by
    apply Subtype.ext
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [sum_mapCoeff_apply, mapCoeff_apply', hL]
    exact Finset.sum_congr rfl fun i _ => (hLi i _).symm
  rw [h2]
  exact map_sum (DirectSum.of (EndForms I M V) k) _ _

end Diagonal

/-! ### The projections of a basis -/

section BasisProj
variable {n : ℕ} (b : Basis (Fin n) ℂ V)

/-- The projection onto the `i`-th basis vector along the others. -/
def basisProj (i : Fin n) : V →L[ℂ] V :=
  LinearMap.toContinuousLinearMap ((b.coord i).smulRight (b i))

theorem basisProj_apply (i : Fin n) (v : V) : basisProj b i v = b.repr v i • b i := rfl

theorem basisProj_basis (i j : Fin n) : basisProj b i (b j) = if i = j then b i else 0 := by
  rw [basisProj_apply, Basis.repr_self, Finsupp.single_apply]
  split_ifs with h h' h'
  · rw [one_smul]
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · rw [zero_smul]

theorem clm_ext_basis {f g : V →L[ℂ] V} (h : ∀ j, f (b j) = g (b j)) : f = g :=
  ContinuousLinearMap.coe_injective (b.ext h)

theorem basisProj_mul (i j : Fin n) :
    basisProj b i * basisProj b j = if i = j then basisProj b i else 0 := by
  refine clm_ext_basis b fun l => ?_
  change basisProj b i (basisProj b j (b l)) = (if i = j then basisProj b i else 0) (b l)
  rw [basisProj_basis b j l]
  by_cases hjl : j = l
  · subst hjl
    by_cases hij : i = j
    · subst hij; simp [basisProj_basis]
    · simp [basisProj_basis, hij]
  · by_cases hij : i = j
    · subst hij; simp [basisProj_basis, hjl]
    · simp [hjl, hij]

theorem basisProj_sum : ∑ i, basisProj b i = 1 := by
  refine clm_ext_basis b fun l => ?_
  rw [_root_.sum_apply, Finset.sum_congr rfl fun i _ => basisProj_basis b i l,
    Finset.sum_ite_eq']
  simp

theorem trC_basisProj (i : Fin n) : trC (basisProj b i) = 1 := by
  rw [trC_apply, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have h (j : Fin n) : Matrix.diag (LinearMap.toMatrix b b (basisProj b i).toLinearMap) j =
      if i = j then 1 else 0 := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change b.repr (basisProj b i (b j)) j = _
    rw [basisProj_basis]
    split_ifs with hij
    · subst hij; simp
    · simp
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_ite_eq]
  simp

/-- An operator diagonal in the basis is the combination of the projections. -/
theorem eq_sum_basisProj (X : V →L[ℂ] V) (c : Fin n → ℂ) (h : ∀ i, X (b i) = c i • b i) :
    X = ∑ i, c i • basisProj b i := by
  refine clm_ext_basis b fun l => ?_
  rw [_root_.sum_apply, h]
  have h' (i : Fin n) : (c i • basisProj b i) (b l) = if i = l then c l • b l else 0 := by
    change c i • basisProj b i (b l) = _
    rw [basisProj_basis]
    split_ifs with hil
    · subst hil; rfl
    · rw [smul_zero]
  rw [Finset.sum_congr rfl fun i _ => h' i, Finset.sum_ite_eq']
  simp

end BasisProj

end CartanDetection
