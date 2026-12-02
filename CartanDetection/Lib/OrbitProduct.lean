module
public import CartanDetection.Lib.WeightInvariance
public import CartanDetection.Lib.OddClasses
public import CartanDetection.Lib.AnticommProducts
public import CartanDetection.Lib.InvolutionOrbits
public import CartanDetection.Lib.PullbackMul
public import CartanDetection.Lib.Construction
public import CartanDetection.Lib.WeightTransgression

/-! The product of the twisted Weyl pullbacks of all fundamental odd characters, up to sign:
`∏_i Ψ^* ch^odd(ρ_i) = ± 2^q ∏_{j ∈ I} κ^* ch^odd(ρ_j) · ∏_{j ∈ O} p₁^* π^* η_j`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

/-- `η_{τ(i)} = -η_i` for every construction. -/
theorem cartanPullback_swap' (C : Construction P) (i : Fin C.reps.length) :
    cartanPullback P (oddCharacter (C.reps.get (C.swap i))) =
      -cartanPullback P (oddCharacter (C.reps.get i)) := by
  obtain ⟨e, he⟩ := C.swap_equiv i
  rw [oddCharacter_of_intertwiner _ _ P.sigma P.sigmaSmooth e he, cartanPullback]
  have h1 := pullback_comp P.sigma P.sigmaSmooth (cartanMap P).val (cartanMap_smooth P)
    (oddCharacter (C.reps.get i))
  have h2 := pullback_congr (f := P.sigma ∘ (cartanMap P).val)
    (g := fun x => ((cartanMap P).val x)⁻¹) (funext (sigma_cartanMap P))
    (P.sigmaSmooth.comp (cartanMap_smooth P)) (cartanMap_smooth P).inv
    (oddCharacter (C.reps.get i))
  exact h1.symm.trans (h2.trans (pullback_inv_oddCharacter _ _ (cartanMap_smooth P)))

variable (C : Construction P)

/-- `A_i = κ^* ch^odd(ρ_i)`. -/
def conjClass (i : Fin C.reps.length) : deRhamAlgebra (flagTorusModel P) (Flag P × TK P) :=
  pullback (conjFamily P) (conjFamily_smooth P) (oddCharacter (C.reps.get i))

/-- `p₁^* π^* η_i`. -/
def baseClass (i : Fin C.reps.length) : deRhamAlgebra (flagTorusModel P) (Flag P × TK P) :=
  pullback Prod.fst (fst_smooth P) (pullback (flagToSpace P) (flagToSpace_smooth P)
    (cartanPullback P (oddCharacter (C.reps.get i))))

theorem pullback_twistedWeyl_eq (i : Fin C.reps.length) :
    pullback (twistedWeylMap P).val (twistedWeyl_smooth P) (oddCharacter (C.reps.get i)) =
      conjClass P C i + baseClass P C i :=
  pullback_twistedWeyl_oddCharacter P _

theorem baseClass_swap (i : Fin C.reps.length) :
    baseClass P C (C.swap i) = -baseClass P C i :=
  (congrArg (fun z => pullback Prod.fst (fst_smooth P)
    (pullback (flagToSpace P) (flagToSpace_smooth P) z)) (cartanPullback_swap' P C i)).trans
    ((congrArg (pullback Prod.fst (fst_smooth P)) (map_neg _ _)).trans (map_neg _ _))

set_option maxHeartbeats 2000000 in
/-- Twisted Weyl pullback of the product of odd characters, first half: the product of all twisted Weyl pullbacks is, up to sign, `2^q` times
the product of the conjugation classes of the orbit representatives times the product of the
base classes of the odd factors. -/
theorem prod_twistedWeyl_signEq :
    SignEq ((List.finRange C.reps.length).map fun i =>
        pullback (twistedWeylMap P).val (twistedWeyl_smooth P) (oddCharacter (C.reps.get i))).prod
      (((2 ^ C.datum.count : ℕ) : deRhamAlgebra (flagTorusModel P) (Flag P × TK P)) *
        (((representativeIndices C.orbitComplement).map (conjClass P C)).prod *
          ((List.finRange C.datum.count).map fun j => baseClass P C (C.orbitComplement j)).prod)) := by
  classical
  have hA (i : Fin C.reps.length) :
      conjClass P C i ∈ oddClasses (flagTorusModel P) (Flag P × TK P) :=
    pullback_mem_oddClasses _ _ (oddCharacter_mem _)
  have hB (i : Fin C.reps.length) :
      baseClass P C i ∈ oddClasses (flagTorusModel P) (Flag P × TK P) :=
    pullback_mem_oddClasses _ _ (pullback_mem_oddClasses _ _
      (pullback_mem_oddClasses _ _ (oddCharacter_mem _)))
  have h := prod_orbits_signEq
    (oddClasses (flagTorusModel P) (Flag P × TK P)).toAddSubgroup
    (fun x hx y hy => odd_anticomm hx hy)
    (fun a ha => by
      have h2 : (2 : ℝ) • a = 0 := by rw [two_smul]; exact ha
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero)
    (conjClass P C) (baseClass P C) hA hB C.swap C.swap_involutive C.orbitComplement
    C.mem_complement (fun i => pullback_conjFamily_swap P C i)
    (baseClass_swap P C)
    (representativeIndices C.orbitComplement)
    (by
      unfold representativeIndices
      exact (List.nodup_finRange _).filter _)
    (fun i => by
      unfold representativeIndices
      simp)
  have he : ((List.finRange C.reps.length).map fun i =>
      pullback (twistedWeylMap P).val (twistedWeyl_smooth P) (oddCharacter (C.reps.get i))) =
      (List.finRange C.reps.length).map fun i => conjClass P C i + baseClass P C i :=
    List.map_congr_left fun i _ => pullback_twistedWeyl_eq P C i
  exact (SignEq.of_eq (congrArg List.prod he)).trans h

set_option maxHeartbeats 4000000 in
/-- The same with the pullback of the product of all fundamental odd characters, as it appears
in the orientation identity. -/
theorem pullback_prod_twistedWeyl_signEq :
    SignEq (pullback (twistedWeylMap P).val (twistedWeyl_smooth P)
        (C.reps.map oddCharacter).prod)
      (((2 ^ C.datum.count : ℕ) : deRhamAlgebra (flagTorusModel P) (Flag P × TK P)) *
        (((representativeIndices C.orbitComplement).map (conjClass P C)).prod *
          ((List.finRange C.datum.count).map fun j => baseClass P C (C.orbitComplement j)).prod)) := by
  have e : pullback (twistedWeylMap P).val (twistedWeyl_smooth P)
      (C.reps.map oddCharacter).prod =
      ((List.finRange C.reps.length).map fun i =>
        pullback (twistedWeylMap P).val (twistedWeyl_smooth P)
          (oddCharacter (C.reps.get i))).prod := by
    refine (pullback_list_prod _ _ _).trans (congrArg List.prod ?_)
    conv_lhs => rw [← List.map_get_finRange C.reps]
    rw [List.map_map, List.map_map]
    rfl
  exact (SignEq.of_eq e).trans (prod_twistedWeyl_signEq P C)

end CartanDetection
