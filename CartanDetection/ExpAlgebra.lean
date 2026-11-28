module
public import Mathlib

/-!
# The algebra of formal exponential sums

For a real vector space `T` with dual `D := Module.Dual ℝ T`, the additive monoid algebra
`AddMonoidAlgebra ℂ D` is the algebra of formal exponential sums `∑ c_μ e^{iμ}`.

* `expEval` evaluates a formal exponential sum as a function `T → ℂ`; it is an injective
  algebra homomorphism (`expEval_injective`, by Dedekind's independence of characters).
* `dirDeriv b` is the formal directional derivative, and `hasDerivAt_expEval`/`deriv_expEval`
  identify it with the actual derivative of the evaluated function.
* `comapDual f` is the pullback along a linear map `f : T' →ₗ[ℝ] T`.
-/

@[expose] public section
noncomputable section

namespace CartanDetection
namespace ExpAlgebra

open AddMonoidAlgebra

variable {T : Type*} [AddCommGroup T] [Module ℝ T]
variable {T' : Type*} [AddCommGroup T'] [Module ℝ T']

/-- The monoid homomorphism `μ ↦ (u ↦ exp (i μ(u)))`. -/
def expHom (T : Type*) [AddCommGroup T] [Module ℝ T] :
    Multiplicative (Module.Dual ℝ T) →* (T → ℂ) where
  toFun m := fun u => Complex.exp (Complex.I * ((Multiplicative.toAdd m) u : ℂ))
  map_one' := by
    funext u
    simp
  map_mul' m n := by
    funext u
    simp [mul_add, Complex.exp_add]

/-- Evaluation of a formal exponential sum `∑ c_μ e^{iμ}` as a function on `T`. -/
def expEval : AddMonoidAlgebra ℂ (Module.Dual ℝ T) →ₐ[ℂ] (T → ℂ) :=
  AddMonoidAlgebra.lift ℂ (T → ℂ) (Module.Dual ℝ T) (expHom T)

@[simp]
theorem expEval_single (μ : Module.Dual ℝ T) (c : ℂ) (u : T) :
    expEval (AddMonoidAlgebra.single μ c) u = c * Complex.exp (Complex.I * (μ u : ℂ)) := by
  simp [expEval, expHom]

/-- The character `u ↦ exp (i μ(u))` of the additive group `T`. -/
def expChar (μ : Module.Dual ℝ T) : Multiplicative T →* ℂ where
  toFun u := Complex.exp (Complex.I * (μ (Multiplicative.toAdd u) : ℂ))
  map_one' := by simp
  map_mul' u v := by simp [mul_add, Complex.exp_add]

theorem expChar_injective : Function.Injective (expChar (T := T)) := by
  intro μ ν h
  by_contra hne
  obtain ⟨u, hu⟩ : ∃ u, μ u ≠ ν u := by
    by_contra hall
    exact hne (LinearMap.ext fun u => not_not.mp fun hu => hall ⟨u, hu⟩)
  have ha : μ u - ν u ≠ 0 := sub_ne_zero.mpr hu
  set u' : T := (Real.pi / (μ u - ν u)) • u with hu'
  have hval : μ u' = ν u' + Real.pi := by
    have : μ u' - ν u' = Real.pi := by
      simp only [hu', map_smul, smul_eq_mul]
      rw [← mul_sub, div_mul_cancel₀ _ ha]
    linarith
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd u')
  simp only [expChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h1
  rw [hval, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
    Complex.exp_pi_mul_I] at h1
  have h0 : Complex.exp (Complex.I * (ν u' : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  apply h0
  linear_combination (-1 / 2 : ℂ) * h1

theorem expEval_eq_linearCombination (a : AddMonoidAlgebra ℂ (Module.Dual ℝ T)) :
    (expEval a : T → ℂ) =
      Finsupp.linearCombination ℂ (fun μ : Module.Dual ℝ T => (expChar μ : T → ℂ)) a.coeff := by
  rw [expEval, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply]
  rfl

/-- Formal exponential sums are determined by their values: `expEval` is injective. -/
theorem expEval_injective : Function.Injective (expEval (T := T)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hli : LinearIndependent ℂ (fun μ : Module.Dual ℝ T => (expChar μ : T → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative T) ℂ).comp _ expChar_injective
  rw [expEval_eq_linearCombination] at ha
  have := linearIndependent_iff.mp hli a.coeff ha
  exact AddMonoidAlgebra.coeff_injective this

theorem expEval_eq_zero_of_forall {a : AddMonoidAlgebra ℂ (Module.Dual ℝ T)}
    (h : ∀ u, expEval a u = 0) : a = 0 :=
  expEval_injective (by rw [map_zero]; funext u; exact h u)

/-- The formal directional derivative `e^{iμ} ↦ i μ(b) e^{iμ}`. -/
def dirDeriv (b : T) :
    AddMonoidAlgebra ℂ (Module.Dual ℝ T) →ₗ[ℂ] AddMonoidAlgebra ℂ (Module.Dual ℝ T) :=
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap ∘ₗ
    Finsupp.lsum ℂ (fun μ : Module.Dual ℝ T =>
      (Complex.I * (μ b : ℂ)) • (Finsupp.lsingle μ : ℂ →ₗ[ℂ] (Module.Dual ℝ T →₀ ℂ))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

@[simp]
theorem dirDeriv_single (b : T) (μ : Module.Dual ℝ T) (c : ℂ) :
    dirDeriv b (AddMonoidAlgebra.single μ c) =
      AddMonoidAlgebra.single μ (Complex.I * (μ b : ℂ) * c) := by
  rw [← AddMonoidAlgebra.smul_single']
  apply AddMonoidAlgebra.coeff_injective
  change (Finsupp.single μ c).sum (fun i => ⇑((Complex.I * (i b : ℂ)) •
    (Finsupp.lsingle i : ℂ →ₗ[ℂ] (Module.Dual ℝ T →₀ ℂ)))) =
      (Complex.I * (μ b : ℂ)) • Finsupp.single μ c
  rw [Finsupp.sum_single_index (by simp)]
  simp

theorem hasDerivAt_expEval (a : AddMonoidAlgebra ℂ (Module.Dual ℝ T)) (b u : T) (s : ℝ) :
    HasDerivAt (fun s : ℝ => expEval a (u + s • b)) (expEval (dirDeriv b a) (u + s • b)) s := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simpa using hasDerivAt_const s (0 : ℂ)
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply]
    exact hx.add hy
  | single μ c =>
    simp only [expEval_single, dirDeriv_single, map_add, map_smul, smul_eq_mul]
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (((μ u + s * μ b : ℝ)) : ℂ))
        (Complex.I * (μ b : ℂ)) s := by
      have h0 : HasDerivAt (fun s : ℝ => ((μ u + s * μ b : ℝ) : ℂ)) ((μ b : ℝ) : ℂ) s := by
        have : HasDerivAt (fun s : ℝ => μ u + s * μ b) (μ b) s := by
          simpa using ((hasDerivAt_id s).mul_const (μ b)).const_add (μ u)
        exact this.ofReal_comp
      exact h0.const_mul Complex.I
    have h2 := (h1.cexp).const_mul c
    convert h2 using 1
    ring

theorem hasDerivAt_expEval_zero (a : AddMonoidAlgebra ℂ (Module.Dual ℝ T)) (b u : T) :
    HasDerivAt (fun s : ℝ => expEval a (u + s • b)) (expEval (dirDeriv b a) u) 0 := by
  simpa using hasDerivAt_expEval a b u 0

theorem deriv_expEval (a : AddMonoidAlgebra ℂ (Module.Dual ℝ T)) (b u : T) :
    deriv (fun s : ℝ => expEval a (u + s • b)) 0 = expEval (dirDeriv b a) u :=
  (hasDerivAt_expEval_zero a b u).deriv

/-- Pullback of formal exponential sums along a linear map `f : T' →ₗ[ℝ] T`,
induced by `μ ↦ μ ∘ₗ f`. -/
def comapDual (f : T' →ₗ[ℝ] T) :
    AddMonoidAlgebra ℂ (Module.Dual ℝ T) →ₐ[ℂ] AddMonoidAlgebra ℂ (Module.Dual ℝ T') :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (f.dualMap.toAddMonoidHom)

@[simp]
theorem comapDual_single (f : T' →ₗ[ℝ] T) (μ : Module.Dual ℝ T) (c : ℂ) :
    comapDual f (AddMonoidAlgebra.single μ c) = AddMonoidAlgebra.single (μ ∘ₗ f) c := by
  simp [comapDual]
  rfl

theorem expEval_comapDual (f : T' →ₗ[ℝ] T) (a : AddMonoidAlgebra ℂ (Module.Dual ℝ T))
    (u' : T') : expEval (comapDual f a) u' = expEval a (f u') := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single μ c => simp

theorem expEval_sum_single {ι : Type*} [Fintype ι] (μ : ι → Module.Dual ℝ T) (u : T) :
    expEval (∑ i, AddMonoidAlgebra.single (μ i) (1 : ℂ)) u =
      ∑ i, Complex.exp (Complex.I * (μ i u : ℂ)) := by
  simp [map_sum, Finset.sum_apply]

theorem expEval_single_sub_single_half (α : Module.Dual ℝ T) (u : T) :
    expEval (AddMonoidAlgebra.single ((1 / 2 : ℝ) • α) (1 : ℂ) -
        AddMonoidAlgebra.single (-((1 / 2 : ℝ) • α)) (1 : ℂ)) u =
      2 * Complex.I * (Real.sin (α u / 2) : ℂ) := by
  simp only [map_sub, Pi.sub_apply, expEval_single, one_mul, LinearMap.smul_apply,
    LinearMap.neg_apply, smul_eq_mul, Complex.ofReal_sin, Complex.sin]
  have e1 : Complex.I * (((1 / 2 : ℝ) * α u : ℝ) : ℂ) = ((α u / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e2 : Complex.I * ((-((1 / 2 : ℝ) * α u) : ℝ) : ℂ) =
      -((α u / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, e2]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    (Complex.exp (((α u / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-((α u / 2 : ℝ) : ℂ) * Complex.I)) * hI

end ExpAlgebra
end CartanDetection
