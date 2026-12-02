module
public import CartanDetection.Lib.OddChernCalculus
public import CartanDetection.Lib.TorusProjection
public import CartanDetection.Lib.LeftInvariantLog
public import CartanDetection.Lib.OddChernClosed

/-! The odd Chern forms of a unitary representation `ρ` of `G` are bi-invariant: they are the
left-invariant extensions of the `Ad`-invariant alternating maps
`Re(c_k · tr(dρ ∧ ⋯ ∧ dρ))`. Their pullbacks under the Cartan map `gK ↦ g σ(g)⁻¹` are the
forms on `X` descended from the alternating maps obtained by precomposition with `1 - dσ`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module
open scoped Manifold ContDiff
namespace CartanDetection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

section Alt
variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Wedge powers of an endomorphism-valued linear map. -/
def altPow (L : E₀ →L[ℝ] (V →L[ℂ] V)) : (m : ℕ) → E₀ [⋀^Fin m]→L[ℝ] (V →L[ℂ] V)
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ E₀ (Fin 0) 1
  | m + 1 => ContinuousAlternatingMap.pairedWedge mulR (mulR (V := V)).continuous₂
      (altPow L m) (ContinuousAlternatingMap.ofSubsingleton ℝ E₀ (V →L[ℂ] V) (0 : Fin 1) L)

omit [FiniteDimensional ℂ V] in
theorem altPow_equivariant (L : E₀ →L[ℝ] (V →L[ℂ] V)) (T : E₀ → E₀)
    (C : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V)) (hL : ∀ x, L (T x) = C (L x)) (h1 : C 1 = 1)
    (hmul : ∀ x y : V →L[ℂ] V, C x * C y = C (x * y)) (m : ℕ) (a : Fin m → E₀) :
    altPow L m (fun i => T (a i)) = C (altPow L m a) := by
  induction m with
  | zero => exact h1.symm
  | succ m ih =>
    exact pairedWedge_equivariant mulR _ (altPow L m)
      (ContinuousAlternatingMap.ofSubsingleton ℝ E₀ (V →L[ℂ] V) (0 : Fin 1) L) T C C C ih
      (fun a => hL (a 0)) (fun a b => hmul _ _) a

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- If `θ_x = L ∘ T` for a linear map `T` on the tangent space at `x`, then the wedge powers of
`θ` at `x` are the wedge powers of `L`, precomposed with `T`. -/
theorem endPow_apply_of (θ : SmoothForm I M (V →L[ℂ] V) 1) (L : E₀ →L[ℝ] (V →L[ℂ] V)) (x : M)
    (T : TangentSpace I x →L[ℝ] E₀)
    (h : ∀ v : Fin 1 → TangentSpace I x, θ.1 x v = L (T (v 0))) (m : ℕ)
    (v : Fin m → TangentSpace I x) :
    (endPow θ m).1 x v = altPow L m (fun i => T (v i)) := by
  induction m with
  | zero => exact oneForm_apply x v
  | succ m ih =>
    rw [endPow_succ, SmoothForm.wedgeWith_apply]
    refine Eq.trans ?_ (ContinuousAlternatingMap.pairedWedge_apply mulR _ (altPow L m) _ _).symm
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ih, h]
    rfl

end Alt

/-! ### The odd Chern forms of a representation are bi-invariant -/

section Group
variable {H₀ : CompactLie} (ρ : UnitaryRep H₀)

/-- The value at the identity of the degree `2k+1` odd Chern form of `ρ`:
`Re(c_k · tr(dρ ∧ ⋯ ∧ dρ))`. -/
def oddAlt (k : ℕ) : H₀.E [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ :=
  (reTrace (oddCoefficient k)).compContinuousAlternatingMap (altPow (repD ρ) (2 * k + 1))

/-- The odd Chern form of `ρ` at `g` is `oddAlt` of the left-translated vectors. -/
theorem oddChernForm_rep_apply (k : ℕ) (g : H₀.G)
    (v : Fin (2 * k + 1) → TangentSpace (model H₀.E) g) :
    (oddChernForm (I := model H₀.E) ⟨ρ.act, ρ.smooth⟩
      ⟨fun g => ρ.act g⁻¹, ρ.smooth.comp (contMDiff_inv _ _)⟩ k).1 g v =
      oddAlt ρ k (fun i => mfderiv (model H₀.E) (model H₀.E) (fun h : H₀.G => g⁻¹ * h) g (v i)) := by
  refine (mapCoeff_apply' (F₁ := ρ.V →L[ℂ] ρ.V) (reTrace (V := ρ.V) (oddCoefficient k)) _ g
    v).trans ?_
  exact congrArg (reTrace (oddCoefficient k))
    (endPow_apply_of _ (repD ρ) g
      (mfderiv (model H₀.E) (model H₀.E) (fun h : H₀.G => g⁻¹ * h) g)
      (fun w => logDerivative_hom_apply ρ.act ρ.smooth g w) (2 * k + 1) v)

/-- The odd Chern form of `ρ` is the left-invariant extension of `oddAlt`. -/
theorem oddChernForm_rep_eq_leftInvariantForm (k : ℕ) :
    (oddChernForm (I := model H₀.E) ⟨ρ.act, ρ.smooth⟩
      ⟨fun g => ρ.act g⁻¹, ρ.smooth.comp (contMDiff_inv _ _)⟩ k).1 =
      leftInvariantForm H₀ (oddAlt ρ k) := by
  funext g
  exact ContinuousAlternatingMap.ext fun v => oddChernForm_rep_apply ρ k g v

/-- `oddAlt` is invariant under the adjoint action. -/
theorem oddAlt_adG (k : ℕ) (s : H₀.G) (a : Fin (2 * k + 1) → H₀.E) :
    oddAlt ρ k (fun i => adG H₀ s (a i)) = oddAlt ρ k a := by
  let C : (ρ.V →L[ℂ] ρ.V) →L[ℝ] (ρ.V →L[ℂ] ρ.V) :=
    (mulR (ρ.act s)) ∘L (mulR (V := ρ.V)).flip (ρ.act s⁻¹)
  have hC (x : ρ.V →L[ℂ] ρ.V) : C x = ρ.act s * (x * ρ.act s⁻¹) := rfl
  have hUi : ρ.act s⁻¹ * ρ.act s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hU : ρ.act s * ρ.act s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h := altPow_equivariant (repD ρ) (adG H₀ s) C
    (fun x => by rw [repD_adG, hC, mul_assoc])
    (by rw [hC, one_mul, hU])
    (fun x y => by
      rw [hC, hC, hC]
      calc ρ.act s * (x * ρ.act s⁻¹) * (ρ.act s * (y * ρ.act s⁻¹))
          = ρ.act s * (x * (ρ.act s⁻¹ * ρ.act s) * (y * ρ.act s⁻¹)) := by noncomm_ring
        _ = ρ.act s * (x * y * ρ.act s⁻¹) := by rw [hUi]; noncomm_ring)
    (2 * k + 1) a
  change reTrace (oddCoefficient k) (altPow (repD ρ) (2 * k + 1) (fun i => adG H₀ s (a i))) =
    reTrace (oddCoefficient k) (altPow (repD ρ) (2 * k + 1) a)
  rw [h, hC, reTrace_mul_comm, mul_assoc, hUi, mul_one]

end Group

/-! ### Pullback under the Cartan map -/

section Cartan
variable {X : SymmetricSpace} (P : Presentation X) (ρ : UnitaryRep P.group)

local notation "IG" => model P.group.E
local notation "IX" => model X.E

/-- The lifted Cartan map `g ↦ g σ(g)⁻¹`. -/
def cartanLift (g : P.group.G) : P.group.G := g * (P.sigma g)⁻¹

theorem cartanLift_smooth : ContMDiff IG IG ∞ (cartanLift P) :=
  contMDiff_id.mul P.sigmaSmooth.inv

theorem cartanMap_comp_proj : (cartanMap P).val ∘ P.proj = cartanLift P :=
  funext (cartanMap P).prop

/-- The differential of the lifted Cartan map in the left trivialization:
`dq_g = Ad_{σ(g)} ∘ (1 - dσ)`. -/
theorem toIdentity_cartanLift (g : P.group.G) (v : TangentSpace IG g) :
    toIdentity P (cartanLift P g) (mfderiv IG IG (cartanLift P) g v) =
      adG P.group (P.sigma g) (toIdentity P g v - dsigma P (toIdentity P g v)) := by
  have hl (a : P.group.G) : ContMDiff IG IG ∞ (fun x : P.group.G => a⁻¹ * x) :=
    contMDiff_const.mul contMDiff_id
  have hq := cartanLift_smooth P
  have hc := conj_smooth P.group (P.sigma g)
  have he : (fun x : P.group.G => (cartanLift P g)⁻¹ * x) ∘ cartanLift P =
      ((fun x : P.group.G => P.sigma g * x * (P.sigma g)⁻¹) ∘ cartanLift P) ∘
        (fun x : P.group.G => g⁻¹ * x) := by
    funext x
    simp only [Function.comp_apply, cartanLift, map_mul, map_inv]
    group
  have h1 := mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IG)
    (g := fun x : P.group.G => (cartanLift P g)⁻¹ * x) (f := cartanLift P) g
    ((hl _).mdifferentiable (by simp) _) (hq.mdifferentiable (by simp) _) rfl v
  have h2 := mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IG)
    (g := (fun x : P.group.G => P.sigma g * x * (P.sigma g)⁻¹) ∘ cartanLift P)
    (f := fun x : P.group.G => g⁻¹ * x) g
    ((hc.comp hq).mdifferentiable (by simp) _) ((hl g).mdifferentiable (by simp) _)
    (inv_mul_cancel g) v
  have h3 := mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IG)
    (g := fun x : P.group.G => P.sigma g * x * (P.sigma g)⁻¹) (f := cartanLift P) 1
    (hc.mdifferentiable (by simp) _) (hq.mdifferentiable (by simp) _)
    (show cartanLift P 1 = 1 by simp [cartanLift]) (toIdentity P g v)
  rw [he] at h1
  refine h1.symm.trans (h2.trans (h3.trans ?_))
  exact congrArg (adG P.group (P.sigma g)) (cartan_derivative P (toIdentity P g v))

/-- The alternating map on `𝔤` whose left-invariant extension is the pullback of the odd Chern
form of `ρ` under `g ↦ g σ(g)⁻¹`: `oddAlt ρ k ∘ (1 - dσ)`. -/
def cartanOddAlt (k : ℕ) : P.group.E [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ :=
  (oddAlt ρ k).compContinuousLinearMap (ContinuousLinearMap.id ℝ P.group.E - dsigma P)

theorem cartanOddAlt_apply (k : ℕ) (a : Fin (2 * k + 1) → P.group.E) :
    cartanOddAlt P ρ k a = oddAlt ρ k (fun i => a i - dsigma P (a i)) := rfl

theorem cartanOddAlt_descending (k : ℕ) : IsDescending P (cartanOddAlt P ρ k) := by
  refine ⟨fun a a' h => ?_, fun k₀ hk a => ?_⟩
  · rw [cartanOddAlt_apply, cartanOddAlt_apply]
    congr 1
    funext i
    have h1 := (mem_sigmaEigenspace_one P _).mp (h i)
    rw [map_sub] at h1
    exact sub_eq_sub_iff_sub_eq_sub.mpr h1.symm
  · rw [cartanOddAlt_apply, cartanOddAlt_apply]
    refine Eq.trans ?_ (oddAlt_adG ρ k k₀ _)
    congr 1
    funext i
    rw [adMap_eq, dsigma_adG P k₀ hk, map_sub]

/-- The pullback of the odd Chern form under the lifted Cartan map, pointwise. -/
theorem oddChernForm_cartanLift_apply (k : ℕ) (f : P.group.G → P.group.G)
    (hf : f = cartanLift P) (g : P.group.G) (v : Fin (2 * k + 1) → TangentSpace IG g) :
    (oddChernForm (I := IG) ⟨ρ.act, ρ.smooth⟩
      ⟨fun g => ρ.act g⁻¹, ρ.smooth.comp (contMDiff_inv _ _)⟩ k).1 (f g)
        (fun i => mfderiv IG IG f g (v i)) =
      cartanOddAlt P ρ k (fun i => toIdentity P g (v i)) := by
  subst hf
  refine (oddChernForm_rep_apply ρ k _ _).trans ?_
  rw [cartanOddAlt_apply]
  refine Eq.trans ?_ (oddAlt_adG ρ k (P.sigma g) _)
  congr 1
  funext i
  exact toIdentity_cartanLift P g (v i)

set_option maxHeartbeats 800000 in
/-- The pullback of the odd Chern form of `ρ` under the Cartan map is the form descended from
`cartanOddAlt`. -/
theorem mpullback_cartanMap_oddChernForm (k : ℕ) :
    SmoothForm.mpullback (cartanMap P).val (cartanMap_smooth P)
        (oddChernForm (I := model P.group.E) ⟨ρ.act, ρ.smooth⟩
          ⟨fun g => ρ.act g⁻¹, ρ.smooth.comp (contMDiff_inv _ _)⟩ k) =
      ⟨descended P (cartanOddAlt P ρ k),
        (descended_smooth P (cartanOddAlt_descending P ρ k)).mem_smoothBundleForms⟩ := by
  apply SmoothForm.mpullback_injective_of_surjective P.projSmooth P.onto
    (fun x => P.projection_submersion.surjective_mfderiv (by simp) x)
  apply Subtype.ext
  rw [SmoothForm.mpullback_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  refine Eq.trans ?_ (mpullback_descended P (cartanOddAlt_descending P ρ k)).symm
  funext g
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mpullback_apply]
  exact oddChernForm_cartanLift_apply P ρ k _ (cartanMap_comp_proj P) g v

/-- The pullback of the odd Chern form of `ρ` under the Cartan map `gK ↦ g σ(g)⁻¹` is the form
descended from a descending alternating map. -/
theorem exists_descending_cartan_oddChernForm (ρ : UnitaryRep P.group) (k : ℕ) :
    ∃ (β : P.group.E [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ) (hβ : IsDescending P β),
      SmoothForm.mpullback (cartanMap P).val (cartanMap_smooth P)
          (oddChernForm (I := model P.group.E) ⟨ρ.act, ρ.smooth⟩
            ⟨fun g => ρ.act g⁻¹, ρ.smooth.comp (contMDiff_inv _ _)⟩ k) =
        ⟨descended P β, (descended_smooth P hβ).mem_smoothBundleForms⟩ :=
  ⟨cartanOddAlt P ρ k, cartanOddAlt_descending P ρ k, mpullback_cartanMap_oddChernForm P ρ k⟩

/-- The class-level statement in each degree. -/
theorem map_cartanMap_closedClass_oddChernForm (k : ℕ) :
    deRhamCohomology.map (cartanMap P).val (cartanMap_smooth P) (2 * k + 1)
        (closedClass (oddChernForm (I := model P.group.E) ⟨ρ.act, ρ.smooth⟩
          ⟨fun g => ρ.act g⁻¹, ρ.smooth.comp (contMDiff_inv _ _)⟩ k)) =
      closedClass (⟨descended P (cartanOddAlt P ρ k),
        (descended_smooth P (cartanOddAlt_descending P ρ k)).mem_smoothBundleForms⟩ :
          SmoothForm IX X.M ℝ (2 * k + 1)) :=
  (map_closedClass _ _ (oddCharacter_closed ρ k)).trans
    (congrArg closedClass (mpullback_cartanMap_oddChernForm P ρ k))

/-- The descended representative is closed. -/
theorem descended_cartanOddAlt_closed (k : ℕ) :
    (⟨descended P (cartanOddAlt P ρ k),
      (descended_smooth P (cartanOddAlt_descending P ρ k)).mem_smoothBundleForms⟩ :
        SmoothForm IX X.M ℝ (2 * k + 1)) ∈ closedForms IX X.M (2 * k + 1) := by
  rw [← mpullback_cartanMap_oddChernForm P ρ k]
  have he := closedForms.coe_mpullback (cartanMap P).val (cartanMap_smooth P) (2 * k + 1)
    ⟨_, oddCharacter_closed ρ k⟩
  exact he ▸ (closedForms.mpullback (cartanMap P).val (cartanMap_smooth P) (2 * k + 1)
    ⟨_, oddCharacter_closed ρ k⟩).2

/-- The pulled-back odd character is the sum of the classes of the descended forms. -/
theorem cartanPullback_oddCharacter_eq_sum :
    cartanPullback P (oddCharacter ρ) =
      ∑ k ∈ Finset.range (finrank ℝ P.group.E + 1),
        DirectSum.of (fun n => deRhamCohomology IX X.M n) (2 * k + 1)
          (closedClass (⟨descended P (cartanOddAlt P ρ k),
            (descended_smooth P (cartanOddAlt_descending P ρ k)).mem_smoothBundleForms⟩ :
              SmoothForm IX X.M ℝ (2 * k + 1))) := by
  classical
  change pullback (cartanMap P).val (cartanMap_smooth P)
    (∑ k ∈ Finset.range (finrank ℝ P.group.E + 1), DirectSum.of _ (2 * k + 1) (closedClass (oddChernForm (I := model P.group.E) ⟨ρ.act, ρ.smooth⟩
      ⟨fun g => ρ.act g⁻¹, ρ.smooth.comp (contMDiff_inv _ _)⟩ k))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pullback, DirectSum.lmap_of, map_cartanMap_closedClass_oddChernForm]

end Cartan

end CartanDetection
