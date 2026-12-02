module
public import CartanDetection.Lib.LiftedPair
public import TauCeti.Geometry.Manifold.Submersion.Split
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic

/-! The Cartan map into the simply connected acting group before its full fixed subgroup
has been identified. Only the inclusion of the stabilizer in the fixed group is needed
for descent. Its differential identifies the tangent space of X with the negative
involution eigenspace, independently of any choice of invariant inner product. -/
@[expose] public section
noncomputable section
open Manifold Function Set
open scoped ContDiff Manifold Topology
namespace CartanDetection.SymmetricSpace
attribute [local instance] IsometryAtlas.charts liftedLieGroup
variable (X : SymmetricSpace) (p : X.M)
local notation "JG" => IsometryAtlas.I X p
local notation "IX" => model X.E

theorem liftedOrbit_submersion : IsSubmersion JG IX ∞ (X.liftedOrbit p) :=
  ((X.liftedOrbit_smooth p).isSubmersionOfComplement_of_surjective_mfderiv (by simp)
    (X.liftedOrbit_deriv_onto p)).isSubmersion

/-- Descend the twisted square along the lifted orbit submersion. -/
def liftedCartan : {c : X.M → X.liftedGroup // ContMDiff IX JG ∞ c ∧
    ∀ g, c (X.liftedOrbit p g) = g * (X.liftedInvolution p g)⁻¹} := by
  let s := X.liftedInvolution p
  have hf : FactorsThrough (fun g => g * (s g)⁻¹) (X.liftedOrbit p) := by
    intro a b h
    have hk : s (a⁻¹ * b) = a⁻¹ * b := X.liftedStabilizer_le_fixed p ((X.liftedOrbit_fiber p a b).mp h)
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at hk
    simp [hk, mul_assoc]
  let ex := (X.liftedOrbit_submersion p).existsUnique_contMDiff_comp_eq (X.liftedOrbit_onto p)
    le_rfl (contMDiff_id.mul (X.liftedInvolution_smooth p).inv) hf
  exact ⟨ex.exists.choose,ex.exists.choose_spec.1,congrFun ex.exists.choose_spec.2⟩

/-- The only global issue in injectivity of the descended map is the component group
of the fixed subgroup. This is an equivalence, not an assertion of connectedness. -/
theorem injective_liftedCartan_iff : Injective (X.liftedCartan p).val ↔ X.liftedFixed p ≤ X.liftedStabilizer p := by
  let s := X.liftedInvolution p
  constructor
  · intro hi a ha
    have h := hi (show (X.liftedCartan p).val (X.liftedOrbit p 1) =
        (X.liftedCartan p).val (X.liftedOrbit p a) by
      simp [(X.liftedCartan p).prop.2, show X.liftedInvolution p a = a from ha])
    simpa using (X.liftedOrbit_fiber p 1 a).mp h
  · intro hk x y h
    obtain ⟨a,rfl⟩ := X.liftedOrbit_onto p x
    obtain ⟨b,rfl⟩ := X.liftedOrbit_onto p y
    simp only [(X.liftedCartan p).prop.2] at h
    apply (X.liftedOrbit_fiber p _ _).mpr (hk ?_)
    change s (a⁻¹ * b) = a⁻¹ * b
    rw [map_mul, map_inv]
    change a * (s a)⁻¹ = b * (s b)⁻¹ at h
    calc (s a)⁻¹ * s b = a⁻¹ * (a * (s a)⁻¹) * s b := by group
         _ = _ := by rw [h]; group

private theorem deriv_twistedSquare {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {L : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [LieGroup L 1 G] (s : G →* G) (hs : MDifferentiableAt L L s 1)
    (v : E) : (show E from mfderiv L L (fun g => g * (s g)⁻¹) 1 v) = v - (show E from mfderiv L L s 1 v) := by
  have hinv := mfderiv_comp_apply_of_eq (1 : G) ((contMDiff_inv L 1).mdifferentiableAt one_ne_zero)
    hs s.map_one v
  let F (g : G) := (id g, (s g)⁻¹)
  have hF := (hasMFDerivAt_id (I := L) (1 : G)).prodMk
    ((((contMDiff_inv L 1).mdifferentiable one_ne_zero _).comp 1 hs).hasMFDerivAt)
  have h := mfderiv_comp_apply_of_eq (f := F) (1 : G) ((contMDiff_mul L 1).mdifferentiableAt one_ne_zero)
    hF.mdifferentiableAt (show F 1 = (1,1) by simp [F]) v
  change mfderiv L L (fun g => g * (s g)⁻¹) 1 v = _ at h
  let M : E × E →L[ℝ] E := mfderiv (L.prod L) L (fun z : G × G => z.1 * z.2) (1,1)
  let w : E := mfderiv L L ((fun g : G => g⁻¹) ∘ s) 1 v
  have hpair : mfderiv L (L.prod L) F 1 v = (v,w) :=
    congrArg (fun A : E →L[ℝ] E × E => A v) hF.mfderiv
  have hw : w = - (show E from mfderiv L L s 1 v) :=
    hinv.trans (GroupLieAlgebra.mfderiv_inv_one_apply (I := L) (G := G) _)
  exact h.trans ((congrArg M hpair).trans ((mfderiv_mul_apply_one (I := L) (G := G) v w).trans
    ((congrArg (v + ·) hw).trans (sub_eq_add_neg ..).symm)))

private theorem der_congr {E F H K N M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    (A : ModelWithCorners ℝ E H) (B : ModelWithCorners ℝ F K)
    [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace M] [ChartedSpace K M]
    {f g : N → M} (h : f = g) (x : N) (v : E) :
    (show F from mfderiv A B f x v) = mfderiv A B g x v := h ▸ rfl

def orbitD : (X.E × X.stabilizerLieModel p) →L[ℝ] X.E := mfderiv JG IX (X.liftedOrbit p) 1
def sigmaD : (X.E × X.stabilizerLieModel p) →L[ℝ] (X.E × X.stabilizerLieModel p) :=
  mfderiv JG JG (X.liftedInvolution p) 1
def cartanD : X.E →L[ℝ] (X.E × X.stabilizerLieModel p) := mfderiv IX JG (X.liftedCartan p).val p

theorem cartanD_orbitD (v) : X.cartanD p (X.orbitD p v) = (v : X.E × X.stabilizerLieModel p) - X.sigmaD p v := by
  let := LieGroup.of_le (I := JG) (G := X.liftedGroup) (by simp : (1 : ℕ∞ω) ≤ ∞)
  have h := mfderiv_comp_apply_of_eq (1 : X.liftedGroup) ((X.liftedCartan p).prop.1.mdifferentiable (by simp) p)
    ((X.liftedOrbit_smooth p).mdifferentiable (by simp) 1) (show X.liftedOrbit p 1 = p from rfl) v
  have eq : (X.liftedCartan p).val ∘ X.liftedOrbit p = _ := funext (X.liftedCartan p).prop.2
  exact h.symm.trans <| (der_congr JG JG eq 1 v).trans <|
    deriv_twistedSquare (X.liftedInvolution p).toMonoidHom
      ((X.liftedInvolution_smooth p).mdifferentiable (by simp) 1) v

theorem orbitD_sigmaD (v) : X.orbitD p (X.sigmaD p v) = - X.orbitD p v := by
  let s := X.liftedInvolution p
  let q := X.liftedOrbit p
  have eq : q ∘ s = X.reflection p ∘ q := by
    funext u
    change (s u).proj.val p = _
    rw [X.proj_liftedInvolution]
    change X.reflection p (u.proj.val (X.reflection p p)) = _
    rw [X.reflection_fix]; rfl
  have h₁ := mfderiv_comp_apply_of_eq 1 ((X.liftedOrbit_smooth p).mdifferentiable (by simp) 1)
    ((X.liftedInvolution_smooth p).mdifferentiable (by simp) 1) s.map_one v
  have h₂ := mfderiv_comp_apply_of_eq 1 ((X.symmetry p).choose_spec.1.mdifferentiable (by simp) p)
    ((X.liftedOrbit_smooth p).mdifferentiable (by simp) 1) (show q 1 = p from rfl) v
  exact h₁.symm.trans <| (der_congr JG IX eq 1 v).trans <|
    h₂.trans (X.reflection_deriv p _)

section Linear
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  (D : A →L[ℝ] B) (C : B →L[ℝ] A) (S : A →L[ℝ] A)
  (hCD : ∀ v, C (D v) = v - S v) (hDS : ∀ v, D (S v) = -D v)

include hCD hDS

theorem ker_eq_fixed (v : A) : D v = 0 ↔ S v = v := by
  constructor
  · intro h
    exact (sub_eq_zero.mp ((hCD v).symm.trans ((congrArg C h).trans C.map_zero))).symm
  · intro h
    have eq := hDS v
    rw [h] at eq
    have hz : (2 : ℝ) • D v = 0 := (two_smul ℝ _).trans ((congrArg (· + D v) eq).trans (neg_add_cancel _))
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem DC_eq_two (hs : Surjective D) (v : B) : D (C v) = (2 : ℝ) • v := by
  obtain ⟨w,rfl⟩ := hs v
  rw [hCD, map_sub, hDS, sub_neg_eq_add, two_smul]

/-- Linear reconstruction from the differentiated Cartan identities. -/
def negativeEquiv (hCD : ∀ v, C (D v) = v - S v) (hDS : ∀ v, D (S v) = -D v) (hs : Surjective D) : Module.End.eigenspace S.toLinearMap (-1) ≃ₗ[ℝ] B := by
  let d := D.toLinearMap.domRestrict (Module.End.eigenspace S.toLinearMap (-1))
  refine LinearEquiv.ofBijective d ⟨(LinearMap.ker_eq_bot.mp ?_), fun v => ?_⟩
  · apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨w,hw⟩ hz
    have h₁ := (ker_eq_fixed D C S hCD hDS w).mp hz
    have h₂ : S w = -w := by simpa using Module.End.mem_eigenspace_iff.mp hw
    have he := h₁.symm.trans h₂
    have hz' : (2 : ℝ) • w = 0 := (two_smul ℝ _).trans ((congrArg (· + w) he).trans (neg_add_cancel w))
    exact Subtype.ext ((smul_eq_zero.mp hz').resolve_left (by norm_num))
  · let w := C ((2 : ℝ)⁻¹ • v)
    have hd : D w = v := by unfold w; rw [DC_eq_two D C S hCD hDS hs, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hc := hCD w
    rw [hd] at hc
    have h₂ : (2 : ℝ) • w = C v := by simp [w]
    have hn : S w = -w := by rw [← h₂, two_smul, sub_eq_add_neg] at hc; exact neg_injective (by simpa using (add_left_cancel hc).symm)
    exact ⟨⟨w,Module.End.mem_eigenspace_iff.mpr (by simpa using hn)⟩,hd⟩

end Linear

local instance actingModelNorm : NormedAddCommGroup (X.E × X.stabilizerLieModel p) :=
  (X.actingGroup p).modelNorm
local instance actingModelSpace : NormedSpace ℝ (X.E × X.stabilizerLieModel p) :=
  (X.actingGroup p).modelSpace

/-- The vertical directions are precisely the positive eigenspace. -/
theorem orbitD_eq_zero_iff (v) : X.orbitD p v = 0 ↔ X.sigmaD p v = v :=
  ker_eq_fixed (A := (X.actingGroup p).E) (B := X.E) (X.orbitD p) (X.cartanD p) (X.sigmaD p) (X.cartanD_orbitD p) (X.orbitD_sigmaD p) v

/-- Twice the inverse to the orbit differential on horizontal directions. -/
theorem orbitD_cartanD (v : X.E) : X.orbitD p (X.cartanD p v) = (2 : ℝ) • v :=
  DC_eq_two (A := (X.actingGroup p).E) (B := X.E) (X.orbitD p) (X.cartanD p) (X.sigmaD p) (X.cartanD_orbitD p) (X.orbitD_sigmaD p) (X.liftedOrbit_deriv_onto p 1) v

/-- The orbit differential identifies the negative eigenspace with the base tangent space. -/
def negativeOrbitEquiv : Module.End.eigenspace (X.sigmaD p).toLinearMap (-1) ≃ₗ[ℝ] X.E :=
  negativeEquiv (A := (X.actingGroup p).E) (B := X.E) (X.orbitD p) (X.cartanD p) (X.sigmaD p) (X.cartanD_orbitD p) (X.orbitD_sigmaD p) (X.liftedOrbit_deriv_onto p 1)

end CartanDetection.SymmetricSpace
