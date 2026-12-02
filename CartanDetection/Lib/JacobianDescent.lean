module
public import CartanDetection.Lib.ProductFormula

/-! The determinant in the product formula is the pullback of a determinant on `G/T_K`, and the
torus factor is the pullback of a product on `T_K`:
`∏_{j ∈ I} A_j = [p₁^* det(C_{j,l}) · p₂^*(ϑ^1 ⋯ ϑ^s)]`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X) (ρ : UnitaryRep P.group)

local notation "IF" => model (FlagManifold.E P)
local notation "IT" => model (WeylBlock.torusModel P)
local notation "IN" => flagTorusModel P
local notation "rk" => finrank ℝ (torusLie P)
local notation "RF" => FormAlg IF (Flag P) ℂ
local notation "RN" => FormAlg IN (Flag P × TK P) ℂ

theorem flagC_mem_center (l : Fin rk) : flagC P ρ l ∈ Subring.center RF := by
  rw [flagC]
  refine Subring.neg_mem _ (Subring.sum_mem _ fun k _ => ?_)
  exact IsHom.mem_center (m := k) (flagC_term_isHom P ρ l k)

/-- The central elements of the form ring of `G/T_K` whose pullback to `G/T_K × T_K` is
central. A commutative ring on which `p₁^*` is a homomorphism of commutative rings. -/
def evenSub : Subring (Subring.center RF) :=
  ((Subring.center RN).comap (pullAlg Prod.fst (fst_smooth P))).comap
    (Subring.subtype (Subring.center RF))

/-- `p₁^*` between the commutative rings. -/
def pullCenter : evenSub P →+* Subring.center RN :=
  ((pullAlg Prod.fst (fst_smooth P)).comp
    ((Subring.subtype (Subring.center RF)).comp (Subring.subtype (evenSub P)))).codRestrict
      (Subring.center RN) fun t => t.2

variable (C : Construction P)

/-- The matrix `(C_{j,l})` on `G/T_K`. -/
def flagJacobian :
    Matrix (Fin (representativeIndices C.orbitComplement).length)
      (Fin (representativeIndices C.orbitComplement).length) (Subring.center RF) :=
  Matrix.of fun a l =>
    ⟨flagC P (C.reps.get ((representativeIndices C.orbitComplement).get a)) (l.cast C.orbitRank),
      flagC_mem_center P _ _⟩

/-- The same matrix with entries in `evenSub`. -/
def flagJacobianE :
    Matrix (Fin (representativeIndices C.orbitComplement).length)
      (Fin (representativeIndices C.orbitComplement).length) (evenSub P) :=
  Matrix.of fun a l =>
    ⟨⟨flagC P (C.reps.get ((representativeIndices C.orbitComplement).get a))
        (l.cast C.orbitRank), flagC_mem_center P _ _⟩,
      pull_flagC_mem_center P _ _⟩

theorem pullCenter_coe (t : evenSub P) :
    ((pullCenter P t : Subring.center RN) : RN) =
      pullAlg Prod.fst (fst_smooth P) ((t : Subring.center RF) : RF) := rfl

theorem pullCenter_flagJacobianE :
    (pullCenter P).mapMatrix (flagJacobianE P C) = jacobianMatrix P C :=
  Matrix.ext fun _ _ => Subtype.ext rfl

theorem subtype_flagJacobianE :
    (Subring.subtype (evenSub P)).mapMatrix (flagJacobianE P C) = flagJacobian P C :=
  Matrix.ext fun _ _ => Subtype.ext rfl

/-- `det(p₁^* C) = p₁^* det(C)`. -/
theorem det_jacobianMatrix :
    ((jacobianMatrix P C).det : RN) =
      pullAlg Prod.fst (fst_smooth P) ((flagJacobian P C).det : RF) := by
  have h1 : pullCenter P (flagJacobianE P C).det = (jacobianMatrix P C).det :=
    (RingHom.map_det (pullCenter P) (flagJacobianE P C)).trans
      (congrArg Matrix.det (pullCenter_flagJacobianE P C))
  have h2 : (Subring.subtype (evenSub P)) (flagJacobianE P C).det = (flagJacobian P C).det :=
    (RingHom.map_det (Subring.subtype (evenSub P)) (flagJacobianE P C)).trans
      (congrArg Matrix.det (subtype_flagJacobianE P C))
  exact (congrArg Subtype.val h1.symm).trans ((pullCenter_coe P _).trans
    (congrArg (fun z : Subring.center RF => pullAlg Prod.fst (fst_smooth P) (z : RF)) h2))

/-- `ϑ^1 ⋯ ϑ^s` on `T_K`. -/
def torusVolumeT : FormAlg IT (TK P) ℂ :=
  (List.ofFn fun l : Fin (representativeIndices C.orbitComplement).length =>
    XT P (l.cast C.orbitRank)).prod

theorem torusVolume_eq :
    torusVolume P C = pullAlg Prod.snd (snd_smooth P) (torusVolumeT P C) := by
  rw [torusVolumeT, map_list_prod, List.map_ofFn]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The product formula**, with both factors pulled back from the factors of
`G/T_K × T_K`. -/
theorem prod_conjClass_pull :
    ((representativeIndices C.orbitComplement).map (conjClass P C)).prod =
      reCl (pullAlg Prod.fst (fst_smooth P) ((flagJacobian P C).det : RF) *
        pullAlg Prod.snd (snd_smooth P) (torusVolumeT P C)) := by
  rw [← det_jacobianMatrix, ← torusVolume_eq]
  exact prod_conjClass P C

end CartanDetection
