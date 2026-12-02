module
public import CartanDetection.Lib.TwistedPullback
public import CartanDetection.Lib.InvariantForms
public import CartanDetection.Lib.SubgroupTangent

/-! Descent of forms from `G` to the flag manifold `G/T_K`: the kernel of the differential of the
projection in left-invariant coordinates, and a criterion for a form on `G` to be basic. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)

/-- The differential at the identity of `h ↦ [g h]`. -/
def flagD (g : P.group.G) : P.group.E →L[ℝ] FlagManifold.E P :=
  mfderiv IG IF (fun h : P.group.G => (QuotientGroup.mk (g * h) : Flag P)) 1

theorem mk_smooth : ContMDiff IG IF ∞ (QuotientGroup.mk : P.group.G → Flag P) :=
  (quotient_submersion P).contMDiff

theorem mfderiv_mk_eq (g : P.group.G) (v : TangentSpace IG g) :
    (mfderiv IG IF (QuotientGroup.mk : P.group.G → Flag P) g v : FlagManifold.E P) =
      flagD P g (toIdentity P g v) := by
  have hl : ContMDiff IG IG ∞ (fun h : P.group.G => g⁻¹ * h) := contMDiff_const.mul contMDiff_id
  have hp : ContMDiff IG IF ∞ (fun h : P.group.G => (QuotientGroup.mk (g * h) : Flag P)) :=
    (mk_smooth P).comp (contMDiff_const.mul contMDiff_id)
  have h := mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IF)
    (g := fun h : P.group.G => (QuotientGroup.mk (g * h) : Flag P))
    (f := fun h : P.group.G => g⁻¹ * h) g
    (hp.mdifferentiable (by simp) _) (hl.mdifferentiable (by simp) _) (inv_mul_cancel g) v
  have he : (fun h : P.group.G => (QuotientGroup.mk (g * h) : Flag P)) ∘
      (fun h : P.group.G => g⁻¹ * h) = QuotientGroup.mk := by
    funext h; simp
  rw [he] at h
  exact h

theorem flagD_mul_torus (g : P.group.G) (s : TK P) (b : P.group.E) :
    flagD P (g * s) b = flagD P g (adMap P s b) := by
  have hc : ContMDiff IG IG ∞ (fun x : P.group.G => (s : P.group.G) * x * (s : P.group.G)⁻¹) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hp : ContMDiff IG IF ∞ (fun h : P.group.G => (QuotientGroup.mk (g * h) : Flag P)) :=
    (mk_smooth P).comp (contMDiff_const.mul contMDiff_id)
  have he : (fun h : P.group.G => (QuotientGroup.mk (g * h) : Flag P)) ∘
      (fun x : P.group.G => (s : P.group.G) * x * (s : P.group.G)⁻¹) =
      fun x => (QuotientGroup.mk (g * s * x) : Flag P) := by
    funext x
    apply QuotientGroup.eq.mpr
    have : (g * ((s : P.group.G) * x * (s : P.group.G)⁻¹))⁻¹ * (g * s * x) = (s : P.group.G) := by
      group
    rw [this]
    exact s.prop
  have h1 := mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IF)
    (g := fun h : P.group.G => (QuotientGroup.mk (g * h) : Flag P))
    (f := fun x : P.group.G => (s : P.group.G) * x * (s : P.group.G)⁻¹) 1
    (hp.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _)
    (show (s : P.group.G) * 1 * (s : P.group.G)⁻¹ = 1 by simp) b
  rw [he] at h1
  exact h1

theorem left_smooth (g : P.group.G) : ContMDiff IG IG ∞ (fun h : P.group.G => g * h) :=
  contMDiff_const.mul contMDiff_id

/-- The differential of left translation by `g` at the identity. -/
def leftT (g : P.group.G) : P.group.E →L[ℝ] TangentSpace IG g :=
  mfderiv IG IG (fun h : P.group.G => g * h) 1

/-- The differential at the identity of the inclusion of the torus. -/
def torusIncl : WeylBlock.torusModel P →L[ℝ] P.group.E :=
  mfderiv (model (WeylBlock.torusModel P)) IG (isotropyTorus P).subtype 1

theorem torusLie_eq_range : torusLie P = LinearMap.range (torusIncl P).toLinearMap :=
  subgroupLie_eq_range P.group _ (WeylBlock.torusData P)

theorem flagD_eq (g : P.group.G) (u : P.group.E) :
    flagD P g u = mfderiv IG IF (QuotientGroup.mk : P.group.G → Flag P) g (leftT P g u) :=
  mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IF)
    (g := (QuotientGroup.mk : P.group.G → Flag P)) (f := fun h : P.group.G => g * h) 1
    ((mk_smooth P).mdifferentiable (by simp) _) ((left_smooth P g).mdifferentiable (by simp) _)
    (mul_one g) u

theorem toIdentity_left (g : P.group.G) (u : P.group.E) :
    toIdentity P g (leftT P g u) = u := by
  have hl : ContMDiff IG IG ∞ (fun h : P.group.G => g⁻¹ * h) := contMDiff_const.mul contMDiff_id
  have h := mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IG)
    (g := fun h : P.group.G => g⁻¹ * h) (f := fun h : P.group.G => g * h) 1
    (hl.mdifferentiable (by simp) _) ((left_smooth P g).mdifferentiable (by simp) _)
    (mul_one g) u
  have he : (fun h : P.group.G => g⁻¹ * h) ∘ (fun h : P.group.G => g * h) = id := by
    funext h; simp
  rw [he, mfderiv_id] at h
  exact h.symm

theorem mfderiv_torus_translate (g : P.group.G) (w : WeylBlock.torusModel P) :
    (mfderiv (model (WeylBlock.torusModel P)) IG (fun k : TK P => g * (k : P.group.G)) 1 w :
      TangentSpace IG g) = leftT P g (torusIncl P w) :=
  mfderiv_comp_apply_of_eq (I := model (WeylBlock.torusModel P)) (I' := IG) (I'' := IG)
    (g := fun h : P.group.G => g * h) (f := (isotropyTorus P).subtype) 1
    ((left_smooth P g).mdifferentiable (by simp) _)
    ((WeylBlock.torusData P).contMDiff_subtypeVal.mdifferentiable (by simp) _) rfl w

/-- The kernel of the differential of `h ↦ [g h]` at the identity is the Lie algebra of the
torus. -/
theorem flagD_eq_zero_iff (g : P.group.G) (u : P.group.E) :
    flagD P g u = 0 ↔ u ∈ torusLie P := by
  have hker := Subgroup.ker_mfderiv_quotientMk (I := IG) (FlagManifold.closedTorus P) g
  rw [torusLie_eq_range]
  constructor
  · intro h0
    have hm : leftT P g u ∈ (mfderiv IG IF (QuotientGroup.mk : P.group.G → Flag P) g).ker :=
      LinearMap.mem_ker.mpr ((flagD_eq P g u).symm.trans h0)
    rw [hker] at hm
    obtain ⟨w, hw⟩ := hm
    have h1 : toIdentity P g (leftT P g (torusIncl P w)) = toIdentity P g (leftT P g u) :=
      congrArg (toIdentity P g) ((mfderiv_torus_translate P g w).symm.trans hw)
    rw [toIdentity_left, toIdentity_left] at h1
    exact ⟨w, h1⟩
  · rintro ⟨w, rfl⟩
    have hm : (mfderiv (model (WeylBlock.torusModel P)) IG
        (fun k : TK P => g * (k : P.group.G)) 1 w : TangentSpace IG g) ∈
        (mfderiv IG IF (QuotientGroup.mk : P.group.G → Flag P) g).ker := by
      rw [hker]
      exact ⟨w, rfl⟩
    have hm' : leftT P g (torusIncl P w) ∈
        (mfderiv IG IF (QuotientGroup.mk : P.group.G → Flag P) g).ker :=
      (mfderiv_torus_translate P g w) ▸ hm
    have h0 := LinearMap.mem_ker.mp hm'
    exact (flagD_eq P g _).trans h0

/-- A criterion for a form on `G` to be basic for `G → G/T_K`. -/
theorem isBasic_mk {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (α : RoughForm IG P.group.G F k)
    (hα : ∀ (g : P.group.G) (s : TK P) (v : Fin k → TangentSpace IG g)
      (w : Fin k → TangentSpace IG (g * (s : P.group.G))),
      (∀ i, toIdentity P g (v i) - adMap P s (toIdentity P (g * s) (w i)) ∈ torusLie P) →
        α g v = α (g * s) w) :
    RoughForm.IsBasic (I := IG) IF (QuotientGroup.mk : P.group.G → Flag P) α := by
  rw [RoughForm.isBasic_iff]
  intro g h hgh v w hvw
  have hs : g⁻¹ * h ∈ isotropyTorus P := QuotientGroup.eq.mp hgh
  have hh : h = g * ((⟨g⁻¹ * h, hs⟩ : TK P) : P.group.G) := by simp
  generalize (⟨g⁻¹ * h, hs⟩ : TK P) = s at hh
  subst hh
  refine hα g s v w fun i => ?_
  rw [← flagD_eq_zero_iff P g, map_sub, sub_eq_zero]
  have h4 : (mfderiv IG IF (QuotientGroup.mk : P.group.G → Flag P) g (v i) : FlagManifold.E P) =
      mfderiv IG IF (QuotientGroup.mk : P.group.G → Flag P) (g * s) (w i) := hvw i
  exact ((mfderiv_mk_eq P g (v i)).symm.trans h4).trans
    ((mfderiv_mk_eq P (g * s) (w i)).trans (flagD_mul_torus P g s _))

end CartanDetection
