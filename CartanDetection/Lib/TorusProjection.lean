module
public import CartanDetection.Lib.FlagDescent
public import CartanDetection.Lib.LeftInvariantLog
public import CartanDetection.Lib.CharacterInvariance

/-! The projection of `𝔤` onto `Lie(T_K)` along its metric complement, its compatibility with
the adjoint action of `T_K`, and the equivariance of the differential of a representation. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E

/-- The adjoint action of the torus fixes its Lie algebra. -/
theorem adMap_torusLie (s : TK P) (u : P.group.E) (hu : u ∈ torusLie P) : adMap P s u = u := by
  rw [torusLie_eq_range] at hu
  obtain ⟨w, rfl⟩ := hu
  have hc : ContMDiff IG IG ∞ (fun x : P.group.G => (s : P.group.G) * x * (s : P.group.G)⁻¹) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have h := mfderiv_comp_apply_of_eq (I := model (WeylBlock.torusModel P)) (I' := IG) (I'' := IG)
    (g := fun x : P.group.G => (s : P.group.G) * x * (s : P.group.G)⁻¹)
    (f := (isotropyTorus P).subtype) 1 (hc.mdifferentiable (by simp) _)
    ((WeylBlock.torusData P).contMDiff_subtypeVal.mdifferentiable (by simp) _) rfl w
  have he : (fun x : P.group.G => (s : P.group.G) * x * (s : P.group.G)⁻¹) ∘
      (isotropyTorus P).subtype = (isotropyTorus P).subtype := by
    funext t
    change (s : P.group.G) * (t : P.group.G) * (s : P.group.G)⁻¹ = t
    rw [(isotropyTorus_comm P s t).eq, mul_inv_cancel_right]
  rw [he] at h
  exact h.symm

theorem isCompl_torusLie : IsCompl (torusLie P) (WeylBlock.normal P) :=
  LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    (show (WeylBlock.metric P).IsSymm from ⟨P.symmB⟩).isRefl (by
      constructor <;> intro v hv <;> by_contra h
      all_goals exact (P.posB _ (fun he => h (Subtype.ext he))).ne' (hv v))

/-- The projection onto `Lie(T_K)` along its metric complement. -/
def prT : P.group.E →L[ℝ] P.group.E :=
  ((torusLie P).subtype ∘ₗ
    Submodule.projectionOnto _ _ (isCompl_torusLie P)).toContinuousLinearMap

theorem prT_mem (x : P.group.E) : prT P x ∈ torusLie P :=
  (Submodule.projectionOnto _ _ (isCompl_torusLie P) x).prop

theorem prT_of_mem (u : P.group.E) (hu : u ∈ torusLie P) : prT P u = u :=
  congrArg Subtype.val
    (Submodule.projectionOnto_apply_left (isCompl_torusLie P) ⟨u, hu⟩)

theorem prT_normal (n : P.group.E) (hn : n ∈ WeylBlock.normal P) : prT P n = 0 := by
  change ((Submodule.projectionOnto _ _ (isCompl_torusLie P) n : torusLie P) :
    P.group.E) = 0
  rw [(Submodule.projectionOnto_apply_eq_zero_iff (isCompl_torusLie P)).mpr hn]
  rfl

theorem sub_prT_mem (x : P.group.E) : x - prT P x ∈ WeylBlock.normal P := by
  rw [← Submodule.projectionOnto_apply_eq_zero_iff (isCompl_torusLie P), map_sub,
    sub_eq_zero]
  exact (Submodule.projectionOnto_apply_left (isCompl_torusLie P) ⟨prT P x, prT_mem P x⟩).symm

theorem adMap_normal (s : TK P) (n : P.group.E) (hn : n ∈ WeylBlock.normal P) :
    adMap P s n ∈ WeylBlock.normal P := by
  intro u hu
  have h := P.adInvariant (s : P.group.G) u n
  change P.B (adMap P s u) (adMap P s n) = P.B u n at h
  rw [adMap_torusLie P s u hu] at h
  exact h.trans (hn u hu)

theorem prT_adMap (s : TK P) (x : P.group.E) : prT P (adMap P s x) = prT P x := by
  have hx : x = prT P x + (x - prT P x) := by abel
  conv_lhs => rw [hx]
  rw [map_add, map_add, adMap_torusLie P s _ (prT_mem P x), prT_of_mem P _ (prT_mem P x),
    prT_normal P _ (adMap_normal P s _ (sub_prT_mem P x)), add_zero]

/-- The projection onto the metric complement of `Lie(T_K)`. -/
def prM : P.group.E →L[ℝ] P.group.E := ContinuousLinearMap.id ℝ P.group.E - prT P

theorem prM_apply (x : P.group.E) : prM P x = x - prT P x := rfl

/-- If `a` and `Ad_s b` differ by an element of `Lie(T_K)`, their complementary parts are
related by `Ad_s`. -/
theorem prM_eq_adMap_prM (s : TK P) (a b : P.group.E) (h : a - adMap P s b ∈ torusLie P) :
    prM P a = adMap P s (prM P b) := by
  have h1 := prT_of_mem P _ h
  rw [map_sub, prT_adMap] at h1
  rw [prM_apply, prM_apply, map_sub, adMap_torusLie P s _ (prT_mem P b)]
  have : prT P a = prT P b + (a - adMap P s b) := by rw [← h1]; abel
  rw [this]
  abel

/-- The differential of a representation at the identity. -/
def repD {H₀ : CompactLie} (ρ : UnitaryRep H₀) : H₀.E →L[ℝ] (ρ.V →L[ℂ] ρ.V) :=
  mfderiv (model H₀.E) 𝓘(ℝ, ρ.V →L[ℂ] ρ.V) ρ.act 1

/-- `dρ(Ad_s z) = ρ(s) dρ(z) ρ(s)⁻¹`. -/
theorem repD_adG {H₀ : CompactLie} (ρ : UnitaryRep H₀) (s : H₀.G) (z : H₀.E) :
    repD ρ (adG H₀ s z) = ρ.act s * repD ρ z * ρ.act s⁻¹ := by
  let L : (ρ.V →L[ℂ] ρ.V) →L[ℝ] (ρ.V →L[ℂ] ρ.V) :=
    (mulR (ρ.act s)) ∘L (mulR (V := ρ.V)).flip (ρ.act s⁻¹)
  have hl : MDifferentiableAt 𝓘(ℝ, ρ.V →L[ℂ] ρ.V) 𝓘(ℝ, ρ.V →L[ℂ] ρ.V) L 1 :=
    (L.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _
  have h := mfderiv_semiconj (ρ.smooth.mdifferentiable (by simp) _)
    ((conj_smooth H₀ s).mdifferentiable (by simp) _) hl (by simp) (map_one ρ.act)
    (by
      funext x
      change ρ.act (s * x * s⁻¹) = ρ.act s * (ρ.act x * ρ.act s⁻¹)
      rw [map_mul, map_mul, mul_assoc]) z
  refine h.trans ?_
  rw [L.hasFDerivAt.hasMFDerivAt.mfderiv]
  change ρ.act s * (repD ρ z * ρ.act s⁻¹) = _
  rw [mul_assoc]

end CartanDetection
