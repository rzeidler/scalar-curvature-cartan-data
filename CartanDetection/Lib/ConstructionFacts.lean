module
public import CartanDetection.Lib.ConstructionDef
public import CartanDetection.Lib.InvolutionOrbits

/-! Consequences of the involution data of the constructed datum. -/
@[expose] public section
noncomputable section
open Manifold TauCeti
open scoped Manifold ContDiff
namespace CartanDetection

variable {X : SymmetricSpace} (P : Presentation X)

/-- `η_{τ(i)} = -η_i` for the odd classes of the fundamental representations. -/
theorem cartanPullback_swap (i : Fin (construction P).reps.length) :
    cartanPullback P (oddCharacter ((construction P).reps.get ((construction P).swap i))) =
      -cartanPullback P (oddCharacter ((construction P).reps.get i)) := by
  obtain ⟨e, he⟩ := (construction P).swap_equiv i
  rw [oddCharacter_of_intertwiner _ _ P.sigma P.sigmaSmooth e he, cartanPullback]
  have h1 := pullback_comp P.sigma P.sigmaSmooth (cartanMap P).val (cartanMap_smooth P)
    (oddCharacter ((construction P).reps.get i))
  have h2 := pullback_congr (f := P.sigma ∘ (cartanMap P).val)
    (g := fun x => ((cartanMap P).val x)⁻¹) (funext (sigma_cartanMap P))
    (P.sigmaSmooth.comp (cartanMap_smooth P)) (cartanMap_smooth P).inv
    (oddCharacter ((construction P).reps.get i))
  exact h1.symm.trans (h2.trans (pullback_inv_oddCharacter _ _ (cartanMap_smooth P)))

/-- The odd class of a `τ`-fixed fundamental representation vanishes on `X`. -/
theorem cartanPullback_fixed (i : Fin (construction P).reps.length)
    (h : (construction P).swap i = i) :
    cartanPullback P (oddCharacter ((construction P).reps.get i)) = 0 := by
  have h1 := cartanPullback_swap P i
  rw [h] at h1
  have h2 : (2 : ℝ) • cartanPullback P (oddCharacter ((construction P).reps.get i)) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end CartanDetection
