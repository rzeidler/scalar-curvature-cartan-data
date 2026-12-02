module
public import CartanDetection.Lib.CharacterForms
public import CartanDetection.Lib.EulerLie
public import CartanDetection.Lib.TwistedWeylLinear
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula

/-! Weyl invariance of the restricted characters of `G` on `Lie(T_K)` at the level of formal
exponential sums, realisation of the root reflections of `K` by elements of the fixed group,
and the transformation of the Weyl denominator and of the Jacobian determinant. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
namespace CartanDetection
open ExpAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-! ### Characters are class functions -/

/-- `exp (Ad_g u) = g exp(u) g⁻¹`. -/
theorem exp_adG (H : CompactLie) (g : H.G) (u : H.E) :
    mulInvariantExp (I := model H.E) (G := H.G) (adG H g u) =
      g * mulInvariantExp (I := model H.E) (G := H.G) u * g⁻¹ :=
  (map_tangentExp H (conjMorphism H g) u).symm

/-- The character of a representation is invariant under the adjoint action. -/
theorem lieCharacter_adG {H : CompactLie} (ρ : UnitaryRep H) (g : H.G) (u : H.E) :
    lieCharacter ρ (adG H g u) = lieCharacter ρ u := by
  unfold lieCharacter
  rw [exp_adG, map_mul, map_mul]
  set A := ρ.act g
  set B := ρ.act (mulInvariantExp (I := model H.E) (G := H.G) u)
  have hinv : ρ.act g⁻¹ * A = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h1 : (A * B * ρ.act g⁻¹).toLinearMap =
      A.toLinearMap * (B.toLinearMap * (ρ.act g⁻¹).toLinearMap) := rfl
  have h2 : (B.toLinearMap * (ρ.act g⁻¹).toLinearMap) * A.toLinearMap = B.toLinearMap := by
    rw [mul_assoc]
    have : (ρ.act g⁻¹).toLinearMap * A.toLinearMap = 1 := congrArg (·.toLinearMap) hinv
    rw [this, mul_one]
  rw [h1, LinearMap.trace_mul_comm, h2]

/-! ### Bilinearity of the bracket in model coordinates -/

section Bracket
variable (H : CompactLie)

theorem gb_smul_left (c : ℝ) (x y : H.E) :
    groupBracket H (c • x) y = c • groupBracket H x y :=
  (fun x y : GroupLieAlgebra (model H.E) H.G => smul_lie c x y) x y

theorem gb_smul_right (c : ℝ) (x y : H.E) :
    groupBracket H x (c • y) = c • groupBracket H x y :=
  (fun x y : GroupLieAlgebra (model H.E) H.G => lie_smul c x y) x y

theorem gb_sub_right (x y z : H.E) :
    groupBracket H x (y - z) = groupBracket H x y - groupBracket H x z :=
  (fun x y z : GroupLieAlgebra (model H.E) H.G => lie_sub x y z) x y z

theorem gb_neg_right (x y : H.E) : groupBracket H x (-y) = -groupBracket H x y :=
  (fun x y : GroupLieAlgebra (model H.E) H.G => lie_neg x y) x y

theorem gb_self (x : H.E) : groupBracket H x x = 0 :=
  (fun x : GroupLieAlgebra (model H.E) H.G => lie_self x) x

theorem gb_skew (x y : H.E) : groupBracket H x y = -groupBracket H y x :=
  (fun x y : GroupLieAlgebra (model H.E) H.G => (lie_skew x y).symm) x y

theorem gb_leibniz (x y z : H.E) :
    groupBracket H x (groupBracket H y z) =
      groupBracket H (groupBracket H x y) z + groupBracket H y (groupBracket H x z) :=
  (fun x y z : GroupLieAlgebra (model H.E) H.G => leibniz_lie x y z) x y z

end Bracket

variable {X : SymmetricSpace} (P : Presentation X)

local notation "AT" => AddMonoidAlgebra ℂ (Module.Dual ℝ (torusLie P))
set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite P).toFinset

/-! ### The normaliser acts trivially on restricted characters -/

/-- If `w` is the restriction to `Lie(T_K)` of the adjoint action of some group element, the
formal character of every representation of `G` is `w`-invariant. -/
theorem comapDual_fch (n : P.group.G) (w : torusLie P →ₗ[ℝ] torusLie P)
    (hw : ∀ u : torusLie P, ((w u : torusLie P) : P.group.E) = adMap P n u)
    (ρ : UnitaryRep P.group) : comapDual w (fch P ρ) = fch P ρ := by
  refine expEval_injective (funext fun u => ?_)
  rw [expEval_comapDual, expEval_fch, expEval_fch, hw, adMap_eq, lieCharacter_adG]

/-! ### Root reflections are realised in the fixed group -/

section Reflection
variable {P}

local notation "𝔤" => GroupLieAlgebra (model P.group.E) P.group.G
local notation "EXP" => mulInvariantExp (I := model P.group.E) (G := P.group.G)

/-- `[x_α, y_α] = α^♯` exactly. -/
theorem RootFrame.bracket_x_y_eq (R : RootFrame P) (α : Φ) :
    groupBracket P.group (R.x α) (R.y α) = (weightSharp P α : P.group.E) := by
  have hmem : groupBracket P.group (R.x α) (R.y α) ∈ torusLie P := by
    refine torusLie_central P _ (bracket_mem_fixed P _ _ (R.x_mem α) (R.y_mem α)) fun u hu => ?_
    have h1 := R.bracket_x u hu α
    have h2 := R.bracket_y u hu α
    rw [gb_leibniz, h1, h2, gb_smul_left, gb_smul_right, gb_self, gb_self, smul_zero, smul_zero,
      add_zero]
  exact (prT_of_mem P _ hmem).symm.trans (R.prT_bracket_x_y_self α)

theorem root_sharp_pos (α : Φ) : 0 < (α : Weight P) (weightSharp P α) := by
  have hne : weightSharp P (α : Weight P) ≠ 0 :=
    (weightSharp P).map_ne_zero_iff.mpr (positiveRoot_ne_zero P α)
  rw [← weightSharp_spec P α (weightSharp P α)]
  exact P.posB _ fun h0 => hne (Subtype.ext h0)

/-- The adjoint action of `exp (s x_α)` rotates `α^♯` towards `y_α`. -/
theorem RootFrame.adG_exp_sharp (R : RootFrame P) (α : Φ) (s : ℝ) :
    adG P.group (EXP (s • R.x α)) (weightSharp P α : P.group.E) =
      Real.cos (Real.sqrt ((α : Weight P) (weightSharp P α)) * s) •
          (weightSharp P α : P.group.E) -
        (Real.sqrt ((α : Weight P) (weightSharp P α)) *
          Real.sin (Real.sqrt ((α : Weight P) (weightSharp P α)) * s)) • R.y α := by
  set c := (α : Weight P) (weightSharp P α) with hc
  set om := Real.sqrt c with hom
  have hww : om * om = c := Real.mul_self_sqrt (root_sharp_pos α).le
  set h : P.group.E := (weightSharp P α : P.group.E) with hh
  have hxh : groupBracket P.group (R.x α) h = (-c) • R.y α := by
    have h1 : groupBracket P.group h (R.x α) = c • R.y α :=
      R.bracket_x h (weightSharp P α).2 α
    rw [gb_skew, h1, neg_smul]
  have hxy : groupBracket P.group (R.x α) (R.y α) = h := R.bracket_x_y_eq α
  let A : P.group.E →L[ℝ] P.group.E := (Module.End.toContinuousLinearMap P.group.E)
    ((groupLieAlgebraEquivModelVectorSpace (I := model P.group.E) (G := P.group.G)).conj
      (LieAlgebra.ad ℝ 𝔤 (R.x α)))
  have hA (v : P.group.E) : A v = groupBracket P.group (R.x α) v := rfl
  let f : ℝ → P.group.E := fun s => adG P.group (EXP (s • R.x α)) h
  have hff : f = fun s => (show P.group.E from tangentAd (I := model P.group.E)
      (EXP (s • R.x α)) h) := funext fun s => by
    change adG P.group (EXP (s • R.x α)) h = _
    rw [adG_eq_adjoint]
    exact (tangentAd_apply (I := model P.group.E) _ _).symm
  let g : ℝ → P.group.E := fun s => Real.cos (om * s) • h - (om * Real.sin (om * s)) • R.y α
  have hf (t : ℝ) : HasDerivAt f (A (f t)) t := by
    rw [hff]
    exact hasDerivAt_tangentAd_mulInvariantExp_smul_apply (I := model P.group.E)
      (G := P.group.G) (R.x α) h t
  have hg (t : ℝ) : HasDerivAt g (A (g t)) t := by
    have e : A (g t) = (-(om * Real.sin (om * t))) • h - (om * (om * Real.cos (om * t))) • R.y α := by
      change groupBracket P.group (R.x α)
        (Real.cos (om * t) • h - (om * Real.sin (om * t)) • R.y α) = _
      rw [gb_sub_right, gb_smul_right, gb_smul_right, hxh, hxy, ← mul_assoc, hww]
      module
    rw [e]
    have h1 : HasDerivAt (fun s : ℝ => Real.cos (om * s)) (-(om * Real.sin (om * t))) t := by
      convert ((hasDerivAt_id' t).const_mul om).cos using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => om * Real.sin (om * s)) (om * (om * Real.cos (om * t))) t := by
      convert (((hasDerivAt_id' t).const_mul om).sin).const_mul om using 1
      ring
    exact (h1.smul_const h).sub (h2.smul_const (R.y α))
  have hv : ∀ _ : ℝ, LipschitzOnWith ‖A‖₊ A Set.univ :=
    fun _ => A.lipschitzWith.lipschitzOnWith
  have hinitial : f 0 = g 0 := by
    have e0 : EXP ((0 : ℝ) • R.x α) = 1 := by
      rw [zero_smul]
      exact mulInvariantExp_zero
    change adG P.group (EXP ((0 : ℝ) • R.x α)) h =
      Real.cos (om * 0) • h - (om * Real.sin (om * 0)) • R.y α
    rw [e0, adG_one]
    simp
  have hfg : f = g := ODE_solution_unique_univ (K := ‖A‖₊)
    (v := fun _ => A) (s := fun _ => Set.univ) (t₀ := 0) hv
    (fun t => ⟨hf t, Set.mem_univ _⟩) (fun t => ⟨hg t, Set.mem_univ _⟩) hinitial
  exact congrFun hfg s

/-- The adjoint action of `exp (s x_α)` fixes the kernel of `α`. -/
theorem RootFrame.adG_exp_ker (R : RootFrame P) (α : Φ) (s : ℝ) (u : torusLie P) (hu : (α : Weight P) u = 0) :
    adG P.group (EXP (s • R.x α)) (u : P.group.E) = u := by
  have h0 : groupBracket P.group (R.x α) (u : P.group.E) = 0 := by
    have h1 : groupBracket P.group (u : P.group.E) (R.x α) = (α : Weight P) u • R.y α :=
      R.bracket_x u u.2 α
    rw [hu, zero_smul] at h1
    rw [gb_skew, h1, neg_zero]
  rw [adG_eq_adjoint]
  exact (tangentAd_apply (I := model P.group.E) _ _).symm.trans
    (tangentAd_mulInvariantExp_smul_apply_eq_self_of_lie_eq_zero (I := model P.group.E) h0 s)

/-- The exponential of an element of `𝔨` is fixed by `σ`. -/
theorem sigma_exp_fixed (v : P.group.E) (hv : v ∈ sigmaEigenspace P 1) :
    P.sigma (EXP v) = EXP v := by
  have h := map_tangentExp P.group (sigmaMorphism P) v
  have h2 : mfderiv (model P.group.E) (model P.group.E) (sigmaMorphism P : P.group.G → P.group.G)
      (1 : P.group.G) v = v := (dsigma_apply P v).symm.trans ((mem_sigmaEigenspace_one P v).mp hv)
  rw [h2] at h
  exact h

/-- **Root reflections are realised in the fixed group.** -/
theorem exists_reflection (α : Φ) : ∃ n : P.group.G, P.sigma n = n ∧ ∀ u : torusLie P,
    adMap P n (u : P.group.E) = (u : P.group.E) -
      (2 * (α : Weight P) u / (α : Weight P) (weightSharp P α)) •
        (weightSharp P α : P.group.E) := by
  obtain ⟨R⟩ := exists_rootFrame P
  set c := (α : Weight P) (weightSharp P α) with hc
  have hc0 : 0 < c := root_sharp_pos α
  have hom : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  refine ⟨EXP ((Real.pi / Real.sqrt c) • R.x α),
    sigma_exp_fixed _ ((sigmaEigenspace P 1).smul_mem _ (R.x_mem α)), fun u => ?_⟩
  have hs := R.adG_exp_sharp α (Real.pi / Real.sqrt c)
  rw [← hc, mul_div_cancel₀ _ hom.ne', Real.cos_pi, Real.sin_pi, mul_zero, zero_smul, sub_zero,
    neg_one_smul] at hs
  let u' : torusLie P := u - ((α : Weight P) u / c) • weightSharp P α
  have hu' : (α : Weight P) u' = 0 := by
    change (α : Weight P) (u - ((α : Weight P) u / c) • weightSharp P α) = 0
    rw [map_sub, map_smul, smul_eq_mul, ← hc, div_mul_cancel₀ _ hc0.ne', sub_self]
  have hk := R.adG_exp_ker α (Real.pi / Real.sqrt c) u' hu'
  have hu : (u : P.group.E) = (u' : P.group.E) +
      ((α : Weight P) u / c) • (weightSharp P α : P.group.E) := by
    change (u : P.group.E) = ((u : P.group.E) -
      ((α : Weight P) u / c) • (weightSharp P α : P.group.E)) + _
    abel
  rw [adMap_eq]
  conv_lhs => rw [hu]
  rw [map_add, map_smul, hk, hs]
  change ((u : P.group.E) - ((α : Weight P) u / c) • (weightSharp P α : P.group.E)) + _ = _
  module

end Reflection

/-! ### Formal derivatives and pullbacks -/

section Formal
variable {T : Type*} [AddCommGroup T] [Module ℝ T] {T' : Type*} [AddCommGroup T'] [Module ℝ T']

/-- Chain rule for the pullback of formal exponential sums. -/
theorem comapDual_dirDeriv (f : T' →ₗ[ℝ] T) (b : T')
    (a : AddMonoidAlgebra ℂ (Module.Dual ℝ T)) :
    comapDual f (dirDeriv (f b) a) = dirDeriv b (comapDual f a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single μ c => simp

theorem dirDeriv_smul_dir (r : ℝ) (b : T) (a : AddMonoidAlgebra ℂ (Module.Dual ℝ T)) :
    dirDeriv (r • b) a = (r : ℂ) • dirDeriv b a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | single μ c =>
    rw [dirDeriv_single, dirDeriv_single, AddMonoidAlgebra.smul_single, smul_eq_mul]
    congr 1
    rw [map_smul, smul_eq_mul]
    push_cast
    ring

theorem dirDeriv_add_dir (b b' : T) (a : AddMonoidAlgebra ℂ (Module.Dual ℝ T)) :
    dirDeriv (b + b') a = dirDeriv b a + dirDeriv b' a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    abel
  | single μ c =>
    rw [dirDeriv_single, dirDeriv_single, dirDeriv_single, ← AddMonoidAlgebra.single_add]
    congr 1
    rw [map_add]
    push_cast
    ring

theorem dirDeriv_sum_dir {ι : Type*} (s : Finset ι) (r : ι → ℝ) (b : ι → T)
    (a : AddMonoidAlgebra ℂ (Module.Dual ℝ T)) :
    dirDeriv (∑ m ∈ s, r m • b m) a = ∑ m ∈ s, (r m : ℂ) • dirDeriv (b m) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := dirDeriv_smul_dir 0 (0 : T) a
    rw [zero_smul, Complex.ofReal_zero, zero_smul] at h
    simpa using h
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dirDeriv_add_dir,
      dirDeriv_smul_dir, ih]

/-- The Jacobian determinant of invariant formal exponential sums transforms by the determinant
of the linear map. -/
theorem comapDual_det_dirDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ T)
    (w : T ≃ₗ[ℝ] T) (χ : ι → AddMonoidAlgebra ℂ (Module.Dual ℝ T))
    (hχ : ∀ a, comapDual w.toLinearMap (χ a) = χ a) :
    comapDual w.toLinearMap (Matrix.of fun a l => dirDeriv (b l) (χ a)).det =
      ((LinearMap.det w.symm.toLinearMap : ℝ) : ℂ) •
        (Matrix.of fun a l => dirDeriv (b l) (χ a)).det := by
  set D : Matrix ι ι (AddMonoidAlgebra ℂ (Module.Dual ℝ T)) :=
    Matrix.of fun a l => dirDeriv (b l) (χ a) with hD
  let φ : ℝ →+* AddMonoidAlgebra ℂ (Module.Dual ℝ T) :=
    (algebraMap ℂ (AddMonoidAlgebra ℂ (Module.Dual ℝ T))).comp (algebraMap ℝ ℂ)
  let N : Matrix ι ι ℝ := LinearMap.toMatrix b b w.symm.toLinearMap
  have hmap : (comapDual w.toLinearMap).toRingHom.mapMatrix D = D * N.map φ := by
    refine Matrix.ext fun a l => ?_
    have h1 : b l = w.toLinearMap (w.symm (b l)) := (w.apply_symm_apply _).symm
    have h2 : w.symm (b l) = ∑ m, N m l • b m := by
      conv_lhs => rw [← b.sum_repr (w.symm (b l))]
      refine Finset.sum_congr rfl fun m _ => ?_
      change _ = LinearMap.toMatrix b b w.symm.toLinearMap m l • b m
      rw [LinearMap.toMatrix_apply]
      rfl
    change comapDual w.toLinearMap (dirDeriv (b l) (χ a)) = _
    conv_lhs => rw [h1]
    rw [comapDual_dirDeriv, hχ, h2, dirDeriv_sum_dir, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    change _ = dirDeriv (b m) (χ a) *
      algebraMap ℂ (AddMonoidAlgebra ℂ (Module.Dual ℝ T)) (N m l : ℂ)
    rw [Algebra.smul_def, mul_comm]
  have h := RingHom.map_det (comapDual w.toLinearMap).toRingHom D
  have hN : (N.map φ).det = φ (LinearMap.det w.symm.toLinearMap) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, LinearMap.det_toMatrix]
  change (comapDual w.toLinearMap).toRingHom D.det = _
  rw [h, hmap, Matrix.det_mul, hN, Algebra.smul_def, mul_comm]
  rfl

/-- The determinant of a reflection is `-1`. -/
theorem det_moduleReflection [FiniteDimensional ℝ T] {x : T} {f : Module.Dual ℝ T}
    (h : f x = 2) : LinearMap.det (Module.reflection h).toLinearMap = -1 := by
  classical
  let b := Module.finBasis ℝ T
  let col : Matrix (Fin (finrank ℝ T)) Unit ℝ := Matrix.of fun i _ => b.repr x i
  let row : Matrix Unit (Fin (finrank ℝ T)) ℝ := Matrix.of fun _ j => f (b j)
  have hM : LinearMap.toMatrix b b (Module.reflection h).toLinearMap = 1 - col * row := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr (Module.reflection h (b j)) i = _
    rw [Module.reflection_apply, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
      Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, b.repr_self, Matrix.one_apply,
      Finsupp.single_apply, smul_eq_mul]
    change _ = _ - b.repr x i * f (b j)
    rw [mul_comm]
    congr 1
    simp only [eq_comm]
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_one_sub_mul_comm, Matrix.det_unique,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply_eq]
  have hx : ∑ i, f (b i) * b.repr x i = f x := by
    conv_rhs => rw [← b.sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  change 1 - ∑ i, f (b i) * b.repr x i = -1
  rw [hx, h]
  norm_num

end Formal

/-! ### Consequences for the reflections -/

section Consequences
variable {P}

/-- The reflection `s_α(u) = u - 2 α(u)/α(α^♯) · α^♯` of `Lie(T_K)`. -/
def rootReflection (α : Φ) : torusLie P ≃ₗ[ℝ] torusLie P :=
  Module.reflection (x := weightSharp P α)
    (f := (2 / (α : Weight P) (weightSharp P α)) • (α : Weight P))
    (by rw [LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (root_sharp_pos α).ne'])

theorem rootReflection_apply (α : Φ) (u : torusLie P) :
    rootReflection α u =
      u - (2 * (α : Weight P) u / (α : Weight P) (weightSharp P α)) • weightSharp P α := by
  rw [rootReflection, Module.reflection_apply, LinearMap.smul_apply, smul_eq_mul]
  congr 2
  ring

theorem rootReflection_symm (α : Φ) : (rootReflection α).symm = rootReflection α := rfl

/-- The reflection `s_α` is the restriction of the adjoint action of an element of the fixed
group. -/
theorem exists_rootReflection (α : Φ) : ∃ n : P.group.G, P.sigma n = n ∧
    ∀ u : torusLie P, ((rootReflection α u : torusLie P) : P.group.E) = adMap P n u := by
  obtain ⟨n, hn, h⟩ := exists_reflection α
  refine ⟨n, hn, fun u => ?_⟩
  rw [h u, rootReflection_apply]
  rfl

/-- The restricted characters of `G` are invariant under the root reflections of `K`. -/
theorem comapDual_rootReflection_fch (α : Φ) (ρ : UnitaryRep P.group) :
    comapDual (rootReflection α).toLinearMap (fch P ρ) = fch P ρ := by
  obtain ⟨n, -, h⟩ := exists_rootReflection α
  exact comapDual_fch P n _ h ρ

theorem det_rootReflection (α : Φ) :
    LinearMap.det (rootReflection α).toLinearMap = -1 := det_moduleReflection _

set_option quotPrecheck false in
local notation "nI" => (representativeIndices C.orbitComplement).length

/-- The Jacobian determinant transforms by the determinant under every linear automorphism of
`Lie(T_K)` induced by the adjoint action. -/
theorem comapDual_det_derivMatrix (C : Construction P) (n : P.group.G)
    (w : torusLie P ≃ₗ[ℝ] torusLie P)
    (hw : ∀ u : torusLie P, ((w u : torusLie P) : P.group.E) = adMap P n u) :
    comapDual w.toLinearMap (derivMatrix P C).det =
      ((LinearMap.det w.symm.toLinearMap : ℝ) : ℂ) • (derivMatrix P C).det := by
  have hM : derivMatrix P C = Matrix.of fun a l =>
      dirDeriv (((torusBasis P).reindex (finCongr C.orbitRank).symm) l)
        (fch P (C.reps.get ((representativeIndices C.orbitComplement).get a))) := by
    refine Matrix.ext fun a l => ?_
    rw [Matrix.of_apply, Basis.reindex_apply]
    rfl
  rw [hM]
  exact comapDual_det_dirDeriv ((torusBasis P).reindex (finCongr C.orbitRank).symm) w
    (fun a => fch P (C.reps.get ((representativeIndices C.orbitComplement).get a)))
    (fun _ => comapDual_fch P n _ hw _)

/-- The Jacobian determinant is anti-invariant under the root reflections of `K`. -/
theorem comapDual_rootReflection_det_derivMatrix (C : Construction P) (α : Φ) :
    comapDual (rootReflection α).toLinearMap (derivMatrix P C).det = -(derivMatrix P C).det := by
  obtain ⟨n, -, h⟩ := exists_rootReflection α
  rw [comapDual_det_derivMatrix C n _ h, rootReflection_symm, det_rootReflection]
  simp

end Consequences

/-! ### The Weyl denominator -/

section Denominator
variable {P}

local notation "Rts" => adjointRoots P.group (isotropyTorus P) (sigmaEigenspace P 1)

theorem rootsK_neg {β : Weight P} (h : β ∈ Rts) : -β ∈ Rts := by
  obtain ⟨h0, x, hx, y, hy, hx0, hxy⟩ := h
  refine ⟨neg_ne_zero.mpr h0, x, hx, -y, (sigmaEigenspace P 1).neg_mem hy, hx0, fun u => ⟨?_, ?_⟩⟩
  · rw [(hxy u).1, LinearMap.neg_apply, neg_smul, smul_neg, neg_neg]
  · rw [gb_neg_right, (hxy u).2, LinearMap.neg_apply, neg_neg, neg_smul, neg_neg]

theorem rootsK_regular {β : Weight P} (h : β ∈ Rts) : β (chamberPoint P) ≠ 0 := by
  obtain ⟨h0, x, -, y, -, hx0, hxy⟩ := h
  exact chamberRegular P β ⟨h0, x, trivial, y, trivial, hx0, hxy⟩

/-- The roots of `K` are permuted by the automorphisms of `Lie(T_K)` induced by the fixed
group. -/
theorem rootsK_comp (n : P.group.G) (hn : P.sigma n = n) (w : torusLie P ≃ₗ[ℝ] torusLie P)
    (hw : ∀ u : torusLie P, ((w u : torusLie P) : P.group.E) = adMap P n u) {β : Weight P}
    (h : β ∈ Rts) : β ∘ₗ w.toLinearMap ∈ Rts := by
  obtain ⟨h0, x, hx, y, hy, hx0, hxy⟩ := h
  have hinv (z : P.group.E) : adG P.group n (adG P.group n⁻¹ z) = z := by
    have h1 := adG_mul P.group n n⁻¹
    rw [mul_inv_cancel, adG_one] at h1
    exact (DFunLike.congr_fun h1 z).symm
  have hinv' (z : P.group.E) : adG P.group n⁻¹ (adG P.group n z) = z := by
    have h1 := adG_mul P.group n⁻¹ n
    rw [inv_mul_cancel, adG_one] at h1
    exact (DFunLike.congr_fun h1 z).symm
  have hn' : P.sigma n⁻¹ = n⁻¹ := by rw [map_inv, hn]
  have hmem (z : P.group.E) (hz : z ∈ sigmaEigenspace P 1) :
      adG P.group n⁻¹ z ∈ sigmaEigenspace P 1 := by
    rw [mem_sigmaEigenspace_one] at hz ⊢
    rw [dsigma_adG P n⁻¹ hn', hz]
  have hbr (u : torusLie P) (z : P.group.E) : groupBracket P.group u (adG P.group n⁻¹ z) =
      adG P.group n⁻¹ (groupBracket P.group ((w u : torusLie P) : P.group.E) z) := by
    rw [adG_bracket, hw, adMap_eq, hinv']
  refine ⟨fun h => h0 ?_, adG P.group n⁻¹ x, hmem x hx, adG P.group n⁻¹ y, hmem y hy,
    fun h => hx0 (by rw [← hinv x, h, map_zero]), fun u => ⟨?_, ?_⟩⟩
  · refine LinearMap.ext fun v => ?_
    have h1 := LinearMap.congr_fun h (w.symm v)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, w.apply_symm_apply] at h1
    exact h1
  · rw [hbr, (hxy (w u)).1, map_smul]
    rfl
  · rw [hbr, (hxy (w u)).2, map_smul]
    rfl

/-- A factor of the Weyl denominator. -/
def weylFactor (β : Weight P) : AT :=
  AddMonoidAlgebra.single ((1 / 2 : ℝ) • β) (1 : ℂ) -
    AddMonoidAlgebra.single (-((1 / 2 : ℝ) • β)) (1 : ℂ)

theorem weylElt_eq_prod : weylElt P = ∏ β ∈ Φ, weylFactor β := rfl

theorem weylFactor_neg (β : Weight P) : weylFactor (-β) = -weylFactor β := by
  rw [weylFactor, weylFactor, smul_neg, neg_neg, neg_sub]

theorem comapDual_weylFactor (f : torusLie P →ₗ[ℝ] torusLie P) (β : Weight P) :
    comapDual f (weylFactor β) = weylFactor (β ∘ₗ f) := by
  rw [weylFactor, map_sub, comapDual_single, comapDual_single, LinearMap.neg_comp,
    LinearMap.smul_comp]
  rfl

/-- The Weyl denominator is invariant up to the sign `(-1)^N` under every automorphism `w` of
`Lie(T_K)` induced by the fixed group, where `N` is the number of positive roots `β` such that
`β ∘ w` is negative. -/
theorem comapDual_weylElt (n : P.group.G) (hn : P.sigma n = n) (w : torusLie P ≃ₗ[ℝ] torusLie P)
    (hw : ∀ u : torusLie P, ((w u : torusLie P) : P.group.E) = adMap P n u) :
    comapDual w.toLinearMap (weylElt P) =
      (-1 : AT) ^ (Finset.filter (fun β : Weight P => β (w (chamberPoint P)) < 0) Φ).card *
        weylElt P := by
  classical
  have hneg (f : Weight P) : (-1 : ℝ) • f = -f := by
    refine LinearMap.ext fun v => ?_
    simp
  have hmem (β : Weight P) : β ∈ Φ ↔ β ∈ Rts ∧ 0 < β (chamberPoint P) :=
    (positiveRootsK_finite P).mem_toFinset
  have hroot (β : Φ) : (β : Weight P) ∘ₗ w.toLinearMap ∈ Rts :=
    rootsK_comp n hn w hw ((hmem β).mp β.2).1
  have hne (β : Φ) : (β : Weight P) (w (chamberPoint P)) ≠ 0 := rootsK_regular (hroot β)
  let e : Φ → ℝ := fun β => if 0 < (β : Weight P) (w (chamberPoint P)) then 1 else -1
  have he (β : Φ) : 0 < e β * (β : Weight P) (w (chamberPoint P)) := by
    by_cases h : 0 < (β : Weight P) (w (chamberPoint P))
    · simp only [e, h, ↓reduceIte, one_mul]
    · have hlt := lt_of_le_of_ne (not_lt.mp h) (hne β)
      simp only [e, h, ↓reduceIte]
      linarith
  have he' (β : Φ) : e β = 1 ∨ e β = -1 := by
    by_cases h : 0 < (β : Weight P) (w (chamberPoint P))
    · exact Or.inl (by simp only [e, h, ↓reduceIte])
    · exact Or.inr (by simp only [e, h, ↓reduceIte])
  have hπmem (β : Φ) : e β • ((β : Weight P) ∘ₗ w.toLinearMap) ∈ Φ := by
    refine (hmem _).mpr ⟨?_, he β⟩
    rcases he' β with h | h <;> rw [h]
    · rw [one_smul]
      exact hroot β
    · rw [hneg]
      exact rootsK_neg (hroot β)
  let π : Φ → Φ := fun β => ⟨e β • ((β : Weight P) ∘ₗ w.toLinearMap), hπmem β⟩
  have hπ (β : Φ) : weylFactor ((β : Weight P) ∘ₗ w.toLinearMap) =
      (if (β : Weight P) (w (chamberPoint P)) < 0 then (-1 : AT) else 1) *
        weylFactor ((π β : Φ) : Weight P) := by
    change _ = _ * weylFactor (e β • ((β : Weight P) ∘ₗ w.toLinearMap))
    by_cases h : 0 < (β : Weight P) (w (chamberPoint P))
    · have h' : ¬ (β : Weight P) (w (chamberPoint P)) < 0 := not_lt.mpr h.le
      simp only [e, h, h', ↓reduceIte, one_mul, one_smul]
    · have hlt := lt_of_le_of_ne (not_lt.mp h) (hne β)
      simp only [e, h, hlt, ↓reduceIte, neg_mul, one_mul]
      rw [hneg, weylFactor_neg, neg_neg]
  have hinj : Function.Injective π := by
    intro β β' h
    have h1 : e β • ((β : Weight P) ∘ₗ w.toLinearMap) =
        e β' • ((β' : Weight P) ∘ₗ w.toLinearMap) := congrArg Subtype.val h
    have h2 : e β • (β : Weight P) = e β' • (β' : Weight P) := by
      refine LinearMap.ext fun v => ?_
      have h3 := LinearMap.congr_fun h1 (w.symm v)
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        w.apply_symm_apply] at h3
      exact h3
    have h4 := LinearMap.congr_fun h2 (chamberPoint P)
    simp only [LinearMap.smul_apply, smul_eq_mul] at h4
    have hp := ((hmem β).mp β.2).2
    have hp' := ((hmem β').mp β'.2).2
    have hee : e β = e β' := by
      rcases he' β with a | a <;> rcases he' β' with b | b <;> rw [a, b] at h4 ⊢ <;> linarith
    rw [hee] at h2
    have hne0 : e β' ≠ 0 := by rcases he' β' with b | b <;> rw [b] <;> norm_num
    exact Subtype.ext (smul_right_injective _ hne0 h2)
  have hbij := (Finite.injective_iff_bijective.mp hinj).prod_comp
    (fun γ : Φ => weylFactor (γ : Weight P))
  rw [weylElt_eq_prod, map_prod]
  simp only [comapDual_weylFactor]
  rw [← Finset.prod_coe_sort Φ (fun β : Weight P => weylFactor (β ∘ₗ w.toLinearMap))]
  simp only [hπ]
  rw [Finset.prod_mul_distrib, hbij,
    Finset.prod_coe_sort Φ (fun β : Weight P =>
      if β (w (chamberPoint P)) < 0 then (-1 : AT) else 1),
    Finset.prod_coe_sort Φ (fun β : Weight P => weylFactor β), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The Weyl denominator is anti-invariant under the reflection `s_α`, provided `α` is the only
positive root of `K` proportional to `α`. -/
theorem comapDual_rootReflection_weylElt (α : Φ)
    (hred : ∀ β ∈ Φ, (∃ r : ℝ, β = r • (α : Weight P)) → β = α) :
    comapDual (rootReflection α).toLinearMap (weylElt P) = -weylElt P := by
  classical
  obtain ⟨n, hn, hw⟩ := exists_rootReflection α
  rw [comapDual_weylElt n hn _ hw]
  set c := (α : Weight P) (weightSharp P α) with hc
  have hc0 : c ≠ 0 := (root_sharp_pos α).ne'
  have hmem (β : Weight P) : β ∈ Φ ↔ β ∈ Rts ∧ 0 < β (chamberPoint P) :=
    (positiveRootsK_finite P).mem_toFinset
  have hs (β : Weight P) (u : torusLie P) : β (rootReflection α u) =
      β u - (2 * (α : Weight P) u / c) * β (weightSharp P α) := by
    rw [rootReflection_apply, map_sub, map_smul, smul_eq_mul]
  have hss (u : torusLie P) : rootReflection α (rootReflection α u) = u :=
    Module.involutive_reflection _ u
  have hαs (u : torusLie P) : (α : Weight P) (rootReflection α u) = -(α : Weight P) u := by
    rw [hs, ← hc]
    field_simp
    ring
  set N := Finset.filter
    (fun β : Weight P => β (rootReflection α (chamberPoint P)) < 0) Φ with hN
  have hαpos := ((hmem α).mp α.2).2
  have hαN : (α : Weight P) ∈ N := by
    refine Finset.mem_filter.mpr ⟨α.2, ?_⟩
    rw [hαs]
    linarith
  let g : Weight P → Weight P := fun β => -(β ∘ₗ (rootReflection α).toLinearMap)
  have hgg (β : Weight P) : g (g β) = β := by
    refine LinearMap.ext fun u => ?_
    change -(-(β (rootReflection α (rootReflection α u)))) = β u
    rw [hss, neg_neg]
  have hgα : g α = α := by
    refine LinearMap.ext fun u => ?_
    change -((α : Weight P) (rootReflection α u)) = _
    rw [hαs, neg_neg]
  have hgN (β : Weight P) (hβ : β ∈ N) : g β ∈ N := by
    obtain ⟨hβΦ, hβneg⟩ := Finset.mem_filter.mp hβ
    refine Finset.mem_filter.mpr ⟨(hmem _).mpr
      ⟨rootsK_neg (rootsK_comp n hn _ hw ((hmem β).mp hβΦ).1), ?_⟩, ?_⟩
    · change 0 < -(β (rootReflection α (chamberPoint P)))
      linarith
    · change -(β (rootReflection α (rootReflection α (chamberPoint P)))) < 0
      rw [hss]
      linarith [((hmem β).mp hβΦ).2]
  have hprod : ∏ β ∈ N.erase (α : Weight P), (-1 : AT) = 1 := by
    refine Finset.prod_involution (fun β _ => g β) (fun β _ => by simp) (fun β hβ _ hfix => ?_)
      (fun β hβ => ?_) (fun β _ => hgg β)
    · obtain ⟨hne, hβN⟩ := Finset.mem_erase.mp hβ
      refine hne (hred β (Finset.mem_filter.mp hβN).1 ⟨β (weightSharp P α) / c, ?_⟩)
      refine LinearMap.ext fun u => ?_
      have h1 := LinearMap.congr_fun hfix u
      change -(β (rootReflection α u)) = β u at h1
      rw [hs] at h1
      rw [LinearMap.smul_apply, smul_eq_mul]
      field_simp
      field_simp at h1
      linarith
    · obtain ⟨hne, hβN⟩ := Finset.mem_erase.mp hβ
      refine Finset.mem_erase.mpr ⟨fun h => hne ?_, hgN β hβN⟩
      rw [← hgg β, h, hgα]
  have hcard : (-1 : AT) ^ N.card = -1 := by
    rw [← Finset.prod_const, ← Finset.mul_prod_erase N _ hαN, hprod, mul_one]
  rw [hcard, neg_one_mul]

end Denominator

end CartanDetection
