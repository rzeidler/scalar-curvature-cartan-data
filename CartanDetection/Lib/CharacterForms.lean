module
public import CartanDetection.Lib.ChernHom
public import CartanDetection.Lib.ExpAlgebra
public import CartanDetection.Lib.CharacterExp
public import CartanDetection.Lib.JacobianDescent
public import CartanDetection.Lib.JointWeights
public import CartanDetection.Lib.RepDifferential

/-! The character identity at the level of forms. The identity
`Δ_K · (W⁰ - W¹) = c · det(∂_{b_l} χ_j)` of functions on `Lie(T_K)` is an identity of formal
exponential sums, by linear independence of characters. Applying the Chern character
`e^{iμ} ↦ exp(i/2π · F_μ)` gives, on `G`,
`c' · det(C_{j,l}) = ch(Δ_K) · (ch(W⁰) - ch(W¹))`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection
open ExpAlgebra

variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "rk" => finrank ℝ (torusLie P)
local notation "RG" => FormAlg IG P.group.G ℂ
local notation "RF" => FormAlg IF (Flag P) ℂ
local notation "𝔱d" => Module.Dual ℝ (torusLie P)
local notation "AT" => AddMonoidAlgebra ℂ (Module.Dual ℝ (torusLie P))

attribute [local instance] centerAlgebra

/-! ### The formal character of a representation of `G` -/

section Rep
variable (ρ : UnitaryRep P.group)

/-- A basis of weight vectors of `ρ|_{T_K}`. -/
def repBasis : Basis (Fin (finrank ℂ ρ.V)) ℂ ρ.V := Classical.choose (pull_flagC_weights P ρ)

/-- The weights of `ρ|_{T_K}`. -/
def repBasisWeights : Fin (finrank ℂ ρ.V) → 𝔱d :=
  Classical.choose (Classical.choose_spec (pull_flagC_weights P ρ))

theorem repBasisWeights_spec :
    (∀ i (u : torusLie P), repD ρ (u : P.group.E) (repBasis P ρ i) =
      (Complex.I * (repBasisWeights P ρ i u : ℂ)) • repBasis P ρ i) ∧
    ∀ l, pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (flagC P ρ l) =
      ∑ i, constElt IG P.group.G
          (cplxEnd (((repBasisWeights P ρ i (torusBasis P l) / (2 * Real.pi) : ℝ) : ℂ))) *
        chWeight P (repBasisWeights P ρ i) :=
  Classical.choose_spec (Classical.choose_spec (pull_flagC_weights P ρ))

/-- The formal character `∑ e^{iμ}` of `ρ|_{T_K}`. -/
def fch : AT := ∑ i, AddMonoidAlgebra.single (repBasisWeights P ρ i) (1 : ℂ)

/-- The formal exponential sum `∑ μ(b_l)/2π · e^{iμ}`. -/
def jacEntry (l : Fin rk) : AT :=
  ∑ i, AddMonoidAlgebra.single (repBasisWeights P ρ i)
    (((repBasisWeights P ρ i (torusBasis P l) / (2 * Real.pi) : ℝ) : ℂ))

/-- The entry `C_l` on `G` is the Chern character of `∑ μ(b_l)/2π · e^{iμ}`. -/
theorem chHom_jacEntry (l : Fin rk) :
    ((chHom P (jacEntry P ρ l) : Subring.center RG) : RG) =
      pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (flagC P ρ l) := by
  rw [(repBasisWeights_spec P ρ).2 l, jacEntry, map_sum]
  exact (map_sum (Subring.subtype (Subring.center RG)) _ _).trans
    (Finset.sum_congr rfl fun i _ => chHom_single P _ _)

theorem jacEntry_eq (l : Fin rk) :
    jacEntry P ρ l =
      ((2 * Real.pi * Complex.I)⁻¹ : ℂ) • dirDeriv (torusBasis P l) (fch P ρ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [fch, map_sum, Finset.smul_sum, jacEntry]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dirDeriv_single, AddMonoidAlgebra.smul_single, smul_eq_mul]
  congr 1
  push_cast
  field_simp

theorem expEval_fch (u : torusLie P) :
    expEval (fch P ρ) u = lieCharacter ρ (u : P.group.E) := by
  rw [fch, expEval_sum_single]
  exact (lieCharacter_eq_sum_fin ρ (repBasis P ρ) _ _ fun i => (repBasisWeights_spec P ρ).1 i u).symm

theorem expEval_dirDeriv_fch (b u : torusLie P) :
    expEval (dirDeriv b (fch P ρ)) u = characterDerivative ρ (b : P.group.E) (u : P.group.E) := by
  rw [← deriv_expEval, characterDerivative]
  congr 1
  funext s
  exact expEval_fch P ρ (u + s • b)

end Rep

/-! ### The Weyl denominator -/

/-- The Weyl denominator `∏ (e^{iα/2} - e^{-iα/2})` as a formal exponential sum. -/
def weylElt : AT :=
  ∏ α ∈ (positiveRootsK_finite P).toFinset,
    (AddMonoidAlgebra.single ((1 / 2 : ℝ) • α) (1 : ℂ) -
      AddMonoidAlgebra.single (-((1 / 2 : ℝ) • α)) (1 : ℂ))

theorem expEval_weylElt (u : torusLie P) : expEval (weylElt P) u = weylDenominator P u := by
  rw [weylElt, map_prod, Finset.prod_apply, weylDenominator]
  exact Finset.prod_congr rfl fun α _ => expEval_single_sub_single_half α u

/-! ### The formal character of a module of the covering group -/

section Cover
variable (W : UnitaryRep (spinCover P).H)

theorem coverD_coverInverse (u : P.group.E) (hu : u ∈ torusLie P) :
    coverD P (coverInverse P u) = u := by
  have h : u ∈ LinearMap.range (coverD P).toLinearMap := by
    rw [range_coverD]
    exact torusLie_le P hu
  obtain ⟨w, rfl⟩ := h
  exact congrArg (coverD P) (coverInverse_coverD P w)

/-- The action of `Lie(T_K)` on a module of the covering group. -/
def coverRep : torusLie P →ₗ[ℝ] (W.V →L[ℂ] W.V) :=
  (repD W).toLinearMap ∘ₗ (coverInverse P).toLinearMap ∘ₗ (torusLie P).subtype

theorem coverRep_apply (u : torusLie P) :
    coverRep P W u = repD W (coverInverse P (u : P.group.E)) := rfl

theorem coverRep_comm (u u' : torusLie P) (v : W.V) :
    coverRep P W u (coverRep P W u' v) = coverRep P W u' (coverRep P W u v) := by
  have h := homDifferential_bracket (spinCover P).H W.act W.smooth
    (coverInverse P (u : P.group.E)) (coverInverse P (u' : P.group.E))
  have h0 : groupBracket (spinCover P).H (coverInverse P (u : P.group.E))
      (coverInverse P (u' : P.group.E)) = 0 := by
    apply coverD_injective P
    rw [coverD_bracket, coverD_coverInverse P _ u.2, coverD_coverInverse P _ u'.2, map_zero]
    exact torusLie_abelian P _ _ u.2 u'.2
  rw [h0, map_zero] at h
  exact DFunLike.congr_fun (sub_eq_zero.mp h.symm) v

theorem exists_cover_weights :
    ∃ (b : Basis (Fin (finrank ℂ W.V)) ℂ W.V) (ν : Fin (finrank ℂ W.V) → 𝔱d),
      ∀ i (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P),
        repD W w (b i) = (Complex.I * (ν i ⟨coverD P w, hw⟩ : ℂ)) • b i := by
  obtain ⟨b, ν, h⟩ := JointWeights.exists_weight_basis (coverRep P W)
    (fun u v w => repD_skew W _ v w) (coverRep_comm P W)
  refine ⟨b, ν, fun i w hw => ?_⟩
  have h1 := h i ⟨coverD P w, hw⟩
  rw [coverRep_apply] at h1
  exact (congrArg (fun z => repD W z (b i)) (coverInverse_coverD P w)).symm.trans h1

/-- A basis of weight vectors of `W`. -/
def coverBasis : Basis (Fin (finrank ℂ W.V)) ℂ W.V := Classical.choose (exists_cover_weights P W)

/-- The weights of `W`, as functionals on `Lie(T_K)`. -/
def coverWeights : Fin (finrank ℂ W.V) → 𝔱d :=
  Classical.choose (Classical.choose_spec (exists_cover_weights P W))

theorem coverWeights_spec (i : Fin (finrank ℂ W.V)) (w : (spinCover P).H.E)
    (hw : coverD P w ∈ torusLie P) :
    repD W w (coverBasis P W i) =
      (Complex.I * (coverWeights P W i ⟨coverD P w, hw⟩ : ℂ)) • coverBasis P W i :=
  Classical.choose_spec (Classical.choose_spec (exists_cover_weights P W)) i w hw

/-- The formal character of `W` on `Lie(T_K)`. -/
def wch : AT := ∑ i, AddMonoidAlgebra.single (coverWeights P W i) (1 : ℂ)

theorem expEval_wch (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P) :
    expEval (wch P W) ⟨coverD P w, hw⟩ = lieCharacter W w := by
  rw [wch, expEval_sum_single]
  exact (lieCharacter_eq_sum_fin W (coverBasis P W) _ _
    fun i => coverWeights_spec P W i w hw).symm

end Cover

/-! ### The identity of formal exponential sums -/

variable (C : Construction P)

set_option quotPrecheck false in
local notation "nI" => (representativeIndices C.orbitComplement).length

/-- The matrix `(∂_{b_l} χ_j)` of formal exponential sums. -/
def derivMatrix : Matrix (Fin nI) (Fin nI) AT :=
  Matrix.of fun a l => dirDeriv (torusBasis P (l.cast C.orbitRank))
    (fch P (C.reps.get ((representativeIndices C.orbitComplement).get a)))

/-- Evaluation of a formal exponential sum at a point. -/
def evalHom (u : torusLie P) : AT →+* ℂ :=
  (Pi.evalRingHom (fun _ : torusLie P => ℂ) u).comp
    (expEval : AT →ₐ[ℂ] (torusLie P → ℂ)).toRingHom

theorem evalHom_apply (u : torusLie P) (a : AT) : evalHom P u a = expEval a u := rfl

theorem evalHom_derivMatrix (u : torusLie P) :
    (evalHom P u).mapMatrix (derivMatrix P C) =
      Matrix.of fun (a l : Fin nI) =>
        characterDerivative (C.reps.get ((representativeIndices C.orbitComplement).get a))
          (Module.finBasis ℝ (torusLie P) (l.cast C.orbitRank) : P.group.E) (u : P.group.E) :=
  Matrix.ext fun a l => expEval_dirDeriv_fch P _ _ u

/-- **The character identity for formal exponential sums.** -/
theorem character_identity_algebra :
    ∃ c : ℂ, c ≠ 0 ∧
      weylElt P * (wch P C.datum.even - wch P C.datum.odd) =
        algebraMap ℂ AT c * (derivMatrix P C).det := by
  obtain ⟨c, hc, h⟩ := C.character_identity
  refine ⟨c, hc, expEval_injective (funext fun u => ?_)⟩
  have hu := coverD_coverInverse P (u : P.group.E) u.2
  have hw : coverD P (coverInverse P (u : P.group.E)) ∈ torusLie P := hu.symm ▸ u.2
  have hu' : u = ⟨coverD P (coverInverse P (u : P.group.E)), hw⟩ := Subtype.ext hu.symm
  have h1 := h (coverInverse P (u : P.group.E)) hw
  rw [map_mul, map_sub, map_mul, Pi.mul_apply, Pi.sub_apply, Pi.mul_apply, expEval_weylElt,
    AlgHom.commutes, Pi.algebraMap_apply, Algebra.algebraMap_self_apply,
    ← evalHom_apply P u (derivMatrix P C).det, RingHom.map_det, RingHom.mapMatrix_apply]
  have h2 := evalHom_derivMatrix P C u
  rw [RingHom.mapMatrix_apply] at h2
  rw [h2]
  rw [hu']
  rw [expEval_wch, expEval_wch]
  exact h1

/-! ### The identity of forms on `G` -/

/-- The central elements of the form ring of `G/T_K` whose pullback to `G` is central. -/
def evenSubG : Subring (Subring.center RF) :=
  ((Subring.center RG).comap
    (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P))).comap
    (Subring.subtype (Subring.center RF))

/-- Pullback to `G` between the commutative rings. -/
def pullCenterG : evenSubG P →+* Subring.center RG :=
  ((pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)).comp
    ((Subring.subtype (Subring.center RF)).comp (Subring.subtype (evenSubG P)))).codRestrict
      (Subring.center RG) fun t => t.2

theorem pull_flagC_mem_centerG (ρ : UnitaryRep P.group) (l : Fin rk) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (flagC P ρ l) ∈
      Subring.center RG := by
  rw [← chHom_jacEntry]
  exact Subtype.property _

/-- The matrix `(C_{j,l})` with entries in `evenSubG`. -/
def flagJacobianG : Matrix (Fin nI) (Fin nI) (evenSubG P) :=
  Matrix.of fun a l =>
    ⟨⟨flagC P (C.reps.get ((representativeIndices C.orbitComplement).get a))
        (l.cast C.orbitRank), flagC_mem_center P _ _⟩,
      pull_flagC_mem_centerG P _ _⟩

/-- The matrix `(∑_μ μ(b_l)/2π · e^{iμ})` of formal exponential sums. -/
def jacAlg : Matrix (Fin nI) (Fin nI) AT :=
  Matrix.of fun a l => jacEntry P (C.reps.get ((representativeIndices C.orbitComplement).get a))
    (l.cast C.orbitRank)

theorem pullCenterG_coe (t : evenSubG P) :
    ((pullCenterG P t : Subring.center RG) : RG) =
      pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        ((t : Subring.center RF) : RF) := rfl

theorem pullCenterG_flagJacobianG :
    (pullCenterG P).mapMatrix (flagJacobianG P C) =
      (chHom P : AT →+* Subring.center RG).mapMatrix (jacAlg P C) :=
  Matrix.ext fun _ _ => Subtype.ext (chHom_jacEntry P _ _).symm

theorem subtype_flagJacobianG :
    (Subring.subtype (evenSubG P)).mapMatrix (flagJacobianG P C) = flagJacobian P C :=
  Matrix.ext fun _ _ => Subtype.ext rfl

/-- `det(C_{j,l})`, pulled back to `G`, is the Chern character of the determinant of formal
exponential sums. -/
theorem pull_det_flagJacobian :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        ((flagJacobian P C).det : RF) =
      ((chHom P (jacAlg P C).det : Subring.center RG) : RG) := by
  have h1 : pullCenterG P (flagJacobianG P C).det = chHom P (jacAlg P C).det :=
    (RingHom.map_det (pullCenterG P) (flagJacobianG P C)).trans
      ((congrArg Matrix.det (pullCenterG_flagJacobianG P C)).trans
        (RingHom.map_det (chHom P : AT →+* Subring.center RG) (jacAlg P C)).symm)
  have h2 : (Subring.subtype (evenSubG P)) (flagJacobianG P C).det = (flagJacobian P C).det :=
    (RingHom.map_det (Subring.subtype (evenSubG P)) (flagJacobianG P C)).trans
      (congrArg Matrix.det (subtype_flagJacobianG P C))
  exact (congrArg (fun z : Subring.center RF =>
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) (z : RF)) h2).symm.trans
      ((pullCenterG_coe P _).symm.trans (congrArg Subtype.val h1))

theorem jacAlg_eq :
    jacAlg P C = ((2 * Real.pi * Complex.I)⁻¹ : ℂ) • derivMatrix P C :=
  Matrix.ext fun _ _ => jacEntry_eq P _ _

theorem det_jacAlg :
    (jacAlg P C).det = ((2 * Real.pi * Complex.I)⁻¹ : ℂ) ^ nI • (derivMatrix P C).det := by
  rw [jacAlg_eq, Matrix.det_smul_of_tower, Fintype.card_fin]

theorem coe_chHom_smul (c : ℂ) (a : AT) :
    ((chHom P (c • a) : Subring.center RG) : RG) =
      cst IG P.group.G c * ((chHom P a : Subring.center RG) : RG) := by
  rw [map_smul, Algebra.smul_def]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The character identity at the level of forms**, on `G`:
`c · det(C_{j,l}) = ch(Δ_K) · (ch(W⁰) - ch(W¹))` with `c ≠ 0`. -/
theorem character_identity_forms :
    ∃ c : ℂ, c ≠ 0 ∧
      cst IG P.group.G c * pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
          ((flagJacobian P C).det : RF) =
        ((chHom P (weylElt P) * (chHom P (wch P C.datum.even) - chHom P (wch P C.datum.odd)) :
          Subring.center RG) : RG) := by
  obtain ⟨c, hc, h⟩ := character_identity_algebra P C
  have hk0 : ((2 * Real.pi * Complex.I)⁻¹ : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hk : ((2 * Real.pi * Complex.I)⁻¹ : ℂ) ^ nI ≠ 0 := pow_ne_zero _ hk0
  refine ⟨c / ((2 * Real.pi * Complex.I)⁻¹ : ℂ) ^ nI, div_ne_zero hc hk, ?_⟩
  have e1 : chHom P (weylElt P) * (chHom P (wch P C.datum.even) - chHom P (wch P C.datum.odd)) =
      chHom P (c • (derivMatrix P C).det) := by
    rw [← map_sub, ← map_mul, h, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have e2 := (congrArg Subtype.val e1).trans (coe_chHom_smul P c _)
  have e3 := (pull_det_flagJacobian P C).trans
    ((congrArg (fun a => ((chHom P a : Subring.center RG) : RG)) (det_jacAlg P C)).trans
      (coe_chHom_smul P _ _))
  rw [e3, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hk]
  exact e2.symm

end CartanDetection
