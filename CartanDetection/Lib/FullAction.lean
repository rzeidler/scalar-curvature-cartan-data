module
public import CartanDetection.Lib.RepDifferential
public import CartanDetection.Lib.Roots
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The full coefficient action is a smooth unitary homomorphism of the spin cover. -/
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Manifold
open scoped Manifold ContDiff TensorProduct InnerProductSpace
namespace CartanDetection

section Tensor
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]

/-- A complex-linear map of operator spaces preserves smoothness of operator families. -/
theorem op_linear_smooth {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] (Λ : (A →L[ℂ] A) →ₗ[ℂ] (B →L[ℂ] B)) {F : M → A →L[ℂ] A}
    (hF : ContMDiff (model E) 𝓘(ℝ, A →L[ℂ] A) ∞ F) :
    ContMDiff (model E) 𝓘(ℝ, B →L[ℂ] B) ∞ (fun m => Λ (F m)) := by
  let lc : (A →L[ℂ] A) →L[ℝ] (B →L[ℂ] B) := (LinearMap.toContinuousLinearMap Λ).restrictScalars ℝ
  have hlc : ContMDiff 𝓘(ℝ, A →L[ℂ] A) 𝓘(ℝ, B →L[ℂ] B) ∞ lc :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := A →L[ℂ] A) (F := B →L[ℂ] B) lc
  exact hlc.comp hF

theorem op_mul_smooth {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] {F G : M → A →L[ℂ] A}
    (hF : ContMDiff (model E) 𝓘(ℝ, A →L[ℂ] A) ∞ F) (hG : ContMDiff (model E) 𝓘(ℝ, A →L[ℂ] A) ∞ G) :
    ContMDiff (model E) 𝓘(ℝ, A →L[ℂ] A) ∞ (fun m => F m * G m) :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := A →L[ℂ] A) (n := ∞)).contMDiff.comp (hF.prodMk_space hG)

theorem mapL_inner {f : A →L[ℂ] A} {g : B →L[ℂ] B} (hf : ∀ x y, ⟪f x, f y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hg : ∀ x y, ⟪g x, g y⟫_ℂ = ⟪x, y⟫_ℂ) (x y : A ⊗[ℂ] B) :
    ⟪TensorProduct.mapL f g x, TensorProduct.mapL f g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [TensorProduct.mapL_apply, TensorProduct.mapL_apply]
  exact TensorProduct.inner_map_map (f.toLinearMap.isometryOfInner hf)
    (g.toLinearMap.isometryOfInner hg) x y

/-- A curve of unitary operators through the identity has skew-adjoint velocity. -/
theorem skew_of_unitary_curve (U : ℝ → A →L[ℂ] A) (U' : A →L[ℂ] A) (hd : HasDerivAt U U' 0)
    (h0 : U 0 = 1) (hu : ∀ t x y, ⟪U t x, U t y⟫_ℂ = ⟪x, y⟫_ℂ) (v w : A) :
    ⟪U' v, w⟫_ℂ = -⟪v, U' w⟫_ℂ := by
  have ev (u : A) : HasDerivAt (fun t => U t u) (U' u) 0 := by
    let e := ((ContinuousLinearMap.apply ℂ A u : (A →L[ℂ] A) →L[ℂ] A).restrictScalars ℝ)
    exact e.hasFDerivAt.comp_hasDerivAt 0 hd
  have hi := (ev v).inner ℂ (ev w)
  have hconst : (fun t => ⟪U t v, U t w⟫_ℂ) = fun _ => ⟪v, w⟫_ℂ := funext fun t => hu t v w
  rw [hconst] at hi
  have h := hi.unique (hasDerivAt_const _ _)
  rw [h0] at h
  change ⟪v, U' w⟫_ℂ + ⟪U' v, w⟫_ℂ = 0 at h
  exact eq_neg_of_add_eq_zero_right h

/-- Smoothness of a tensor product of two smooth operator families. -/
theorem mapL_smooth {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] {F : M → A →L[ℂ] A} {G : M → B →L[ℂ] B}
    (hF : ContMDiff (model E) 𝓘(ℝ, A →L[ℂ] A) ∞ F) (hG : ContMDiff (model E) 𝓘(ℝ, B →L[ℂ] B) ∞ G) :
    ContMDiff (model E) 𝓘(ℝ, (A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B)) ∞
      (fun m => TensorProduct.mapL (F m) (G m)) := by
  let l : (A →L[ℂ] A) →ₗ[ℂ] ((A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B)) :=
    { toFun f := TensorProduct.mapL f 1
      map_add' := fun _ _ => TensorProduct.mapL_add_left ..
      map_smul' := fun _ _ => TensorProduct.mapL_smul_left .. }
  let r : (B →L[ℂ] B) →ₗ[ℂ] ((A ⊗[ℂ] B) →L[ℂ] (A ⊗[ℂ] B)) :=
    { toFun f := TensorProduct.mapL 1 f
      map_add' := fun _ _ => TensorProduct.mapL_add_right ..
      map_smul' := fun _ _ => TensorProduct.mapL_smul_right .. }
  refine (op_mul_smooth (op_linear_smooth l hF) (op_linear_smooth r hG)).congr fun m => ?_
  change TensorProduct.mapL (F m) (G m) = TensorProduct.mapL (F m) 1 * TensorProduct.mapL 1 (G m)
  rw [← TensorProduct.mapL_mul, one_mul, mul_one]

theorem sumOp_apply (a : A →L[ℂ] A) (b : B →L[ℂ] B) (x : WithLp 2 (A × B)) :
    HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) a b x = WithLp.toLp 2 (a x.ofLp.1, b x.ofLp.2) := rfl

/-- Smoothness of block-diagonal operator families. -/
theorem sumOp_smooth {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] {F : M → A →L[ℂ] A} {G : M → B →L[ℂ] B}
    (hF : ContMDiff (model E) 𝓘(ℝ, A →L[ℂ] A) ∞ F) (hG : ContMDiff (model E) 𝓘(ℝ, B →L[ℂ] B) ∞ G) :
    ContMDiff (model E) 𝓘(ℝ, WithLp 2 (A × B) →L[ℂ] WithLp 2 (A × B)) ∞
      (fun m => HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) (F m) (G m)) := by
  let l : (A →L[ℂ] A) →ₗ[ℂ] (WithLp 2 (A × B) →L[ℂ] WithLp 2 (A × B)) :=
    { toFun f := HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) f 0
      map_add' := fun _ _ => by
        apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
        ext <;> first | rfl | exact (add_zero _).symm | exact (zero_add _).symm | exact (smul_zero _).symm
      map_smul' := fun _ _ => by
        apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
        ext <;> first | rfl | exact (add_zero _).symm | exact (zero_add _).symm | exact (smul_zero _).symm }
  let r : (B →L[ℂ] B) →ₗ[ℂ] (WithLp 2 (A × B) →L[ℂ] WithLp 2 (A × B)) :=
    { toFun f := HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) 0 f
      map_add' := fun _ _ => by
        apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
        ext <;> first | rfl | exact (add_zero _).symm | exact (zero_add _).symm | exact (smul_zero _).symm
      map_smul' := fun _ _ => by
        apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
        ext <;> first | rfl | exact (add_zero _).symm | exact (zero_add _).symm | exact (smul_zero _).symm }
  refine ((op_linear_smooth l hF).add (op_linear_smooth r hG)).congr fun m => ?_
  change HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) (F m) (G m) =
    HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) (F m) 0 + HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) 0 (G m)
  apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
  ext <;> first | rfl | exact (add_zero _).symm | exact (zero_add _).symm | exact (smul_zero _).symm

theorem sumOp_mul (a a' : A →L[ℂ] A) (b b' : B →L[ℂ] B) :
    HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) (a * a') (b * b') =
      HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) a b * HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) a' b' := by
  apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
  ext <;> first | rfl | exact (add_zero _).symm | exact (zero_add _).symm | exact (smul_zero _).symm

theorem sumOp_one : HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) (1 : A →L[ℂ] A) (1 : B →L[ℂ] B) = 1 := by
  apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
  ext <;> first | rfl | exact (add_zero _).symm | exact (zero_add _).symm | exact (smul_zero _).symm

theorem sumOp_inner {a : A →L[ℂ] A} {b : B →L[ℂ] B} (ha : ∀ x y, ⟪a x, a y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hb : ∀ x y, ⟪b x, b y⟫_ℂ = ⟪x, y⟫_ℂ) (x y : WithLp 2 (A × B)) :
    ⟪HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) a b x, HermitianSpace.sumOp (A := ⟨A⟩) (B := ⟨B⟩) a b y⟫_ℂ =
      ⟪x, y⟫_ℂ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (ha _ _) (hb _ _)

end Tensor

section Action
variable {H : CompactLie}

theorem tensorAction_mul (g h : H.G) : ∀ rs : List (UnitaryRep H),
    tensorAction (g * h) rs = tensorAction g rs * tensorAction h rs
  | [] => (one_mul (1 : ℂ →L[ℂ] ℂ)).symm
  | r :: rs => by
    change TensorProduct.mapL (r.act (g * h)) (tensorAction (g * h) rs) =
      TensorProduct.mapL (r.act g) (tensorAction g rs) * TensorProduct.mapL (r.act h) (tensorAction h rs)
    rw [map_mul, tensorAction_mul g h rs, TensorProduct.mapL_mul]

theorem tensorAction_one : ∀ rs : List (UnitaryRep H), tensorAction (1 : H.G) rs = 1
  | [] => rfl
  | r :: rs => by
    change TensorProduct.mapL (r.act 1) (tensorAction 1 rs) = 1
    rw [map_one, tensorAction_one rs]
    exact TensorProduct.mapL_id_id

theorem tensorAction_inner (g : H.G) : ∀ (rs : List (UnitaryRep H)) (x y : (tensorSpace rs).V),
    ⟪tensorAction g rs x, tensorAction g rs y⟫_ℂ = ⟪x, y⟫_ℂ
  | [], _, _ => rfl
  | r :: rs, x, y => mapL_inner (r.unitary g) (tensorAction_inner g rs) x y

theorem tensorAction_smooth {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (γ : M → H.G)
    (hγ : ContMDiff (model E) (model H.E) ∞ γ) : ∀ rs : List (UnitaryRep H),
    ContMDiff (model E) 𝓘(ℝ, (tensorSpace rs).Op) ∞ (fun m => tensorAction (γ m) rs)
  | [] => contMDiff_const
  | r :: rs => mapL_smooth (r.smooth.comp hγ) (tensorAction_smooth γ hγ rs)

end Action

section Full
variable {X : SymmetricSpace} {P : Presentation X} (D : CartanDatum P)

theorem fullAction_mul (g h : (spinCover P).H.G) :
    fullAction D (g * h) = fullAction D g * fullAction D h := by
  unfold fullAction
  rw [map_mul, map_mul, map_mul, tensorAction_mul, sumOp_mul, TensorProduct.mapL_mul]

theorem fullAction_one : fullAction D 1 = 1 := by
  unfold fullAction
  rw [map_one, map_one, map_one, tensorAction_one, sumOp_one]
  exact TensorProduct.mapL_id_id

/-- The full action as a monoid homomorphism into the operator algebra. -/
def fullHom : (spinCover P).H.G →* (fullSpace D).Op where
  toFun := fullAction D
  map_one' := fullAction_one D
  map_mul' := fullAction_mul D

theorem fullAction_smooth :
    ContMDiff (model (spinCover P).H.E) 𝓘(ℝ, (fullSpace D).Op) ∞ (fullAction D) :=
  mapL_smooth (sumOp_smooth D.even.smooth D.odd.smooth)
    (tensorAction_smooth (spinCover P).q (spinCover P).smooth _)

theorem fullAction_inner (h : (spinCover P).H.G) (x y : (fullSpace D).V) :
    ⟪fullAction D h x, fullAction D h y⟫_ℂ = ⟪x, y⟫_ℂ :=
  mapL_inner (sumOp_inner (D.even.unitary h) (D.odd.unitary h)) (tensorAction_inner _ _) x y

theorem infinitesimal_bracket (a b : (spinCover P).H.E) :
    infinitesimal D (groupBracket (spinCover P).H a b) =
      infinitesimal D a * infinitesimal D b - infinitesimal D b * infinitesimal D a :=
  homDifferential_bracket (spinCover P).H (fullHom D) (fullAction_smooth D) a b

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold in
/-- Unitarity differentiates to skew-adjointness of the infinitesimal action. -/
theorem infinitesimal_skew (a : (spinCover P).H.E) (v w : (fullSpace D).V) :
    ⟪infinitesimal D a v, w⟫_ℂ = -⟪v, infinitesimal D a w⟫_ℂ := by
  let Hc := (spinCover P).H
  let γ (t : ℝ) : Hc.G := mulInvariantExp (I := model Hc.E) (G := Hc.G) (t • a)
  have hd : HasDerivAt (fun t => fullAction D (γ t)) (infinitesimal D a) 0 :=
    ((fullAction_smooth D).mdifferentiable (by simp) 1).hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero a
  have hγ0 : γ 0 = 1 := by simp only [γ, zero_smul]; exact mulInvariantExp_zero
  exact skew_of_unitary_curve (fun t => fullAction D (γ t)) (infinitesimal D a) hd
    (by change fullAction D (γ 0) = 1; rw [hγ0, fullAction_one])
    (fun t x y => fullAction_inner D (γ t) x y) v w

end Full

end CartanDetection
