module
public import CartanDetection.Lib.ProductIntegral
public import CartanDetection.Lib.InvariantClasses
public import CartanDetection.Lib.CoverCharacterFlag
public import CartanDetection.Lib.FlagIdentity
public import CartanDetection.Lib.TorusFactor
public import CartanDetection.Lib.TwistedWeylDegree
public import CartanDetection.Lib.AssemblyTools
public import CartanDetection.Lib.PullbackMul

/-! Assembly of degree detection from the orientation identity: the pullback of the product of
odd characters under the twisted Weyl map is computed on `G/T_K × T_K`, the character identity
and the comparison with the Chern–Weil character move the computation to `X`, and duality for
invariant forms shows that the detection class is concentrated in top degree. The only input
not proved in this file is the Euler constant of `G/T_K → X` (`EulerInput`). -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

variable {X : SymmetricSpace} (P : Presentation X) (C : Construction P)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "IT" => model (WeylBlock.torusModel P)
local notation "IN" => flagTorusModel P
local notation "IX" => model X.E
local notation "RF" => FormAlg IF (Flag P) ℂ
local notation "RN" => FormAlg IN (Flag P × TK P) ℂ
local notation "dF" => finrank ℝ (FlagManifold.E P)
local notation "dT" => finrank ℝ (WeylBlock.torusModel P)
local notation "dN" => finrank ℝ (FlagManifold.E P × WeylBlock.torusModel P)

attribute [local instance] centerAlgebra cenAlgebra

/-- The torus factor is a real closed form; its class is homogeneous of top degree on `T_K`. -/
theorem exists_torusClass :
    ∃ tcl : deRhamCohomology IT (TK P) dT,
      reCl (torusVolumeT P C) = DirectSum.of _ dT tcl ∧
        torusVolumeT P C ∈ realClosed (I := IT) (M := TK P) := by
  obtain ⟨o, τ, h, -⟩ := torusVolumeT_integral_ne_zero P C
  have hc := mem_closedForms_of_finrank_le (I := IT) (M := TK P) le_rfl τ
  exact ⟨closedClass τ, by rw [h]; exact reCl_cx hc, by rw [h]; exact cx_mem_realClosed hc⟩

set_option maxHeartbeats 4000000 in
theorem reCl_jac_torus (tcl : deRhamCohomology IT (TK P) dT)
    (ht : reCl (torusVolumeT P C) = DirectSum.of _ dT tcl)
    (hm : torusVolumeT P C ∈ realClosed (I := IT) (M := TK P)) :
    reCl (((jacobianMatrix P C).det : RN) * torusVolume P C) =
      pullback Prod.snd (snd_smooth P) (DirectSum.of _ dT tcl) *
        pullback Prod.fst (fst_smooth P) (jacClass P C) := by
  have hcomm : ((jacobianMatrix P C).det : RN) * torusVolume P C =
      pullAlg Prod.snd (snd_smooth P) (torusVolumeT P C) *
        pullAlg Prod.fst (fst_smooth P) ((flagJacobian P C).det : RF) :=
    ((Subring.mem_center_iff.mp (jacobianMatrix P C).det.2 (torusVolume P C)).symm).trans
      (congrArg₂ (fun a b => a * b) (torusVolume_eq P C) (det_jacobianMatrix P C))
  exact (congrArg reCl hcomm).trans
    ((reCl_mul (pullAlg_mem_realClosed _ _ hm)
      (pullAlg_mem_realClosed _ _ (flagJacobian_det_mem_realClosed P C))).trans
      (congrArg₂ (fun a b => a * b)
        ((reCl_pullAlg _ _ hm).trans (congrArg _ ht))
        (reCl_pullAlg _ _ (flagJacobian_det_mem_realClosed P C))))

set_option maxHeartbeats 4000000 in
theorem baseProd_eq :
    ((List.finRange C.datum.count).map fun j => baseClass P C (C.orbitComplement j)).prod =
      pullback Prod.fst (fst_smooth P)
        (pullback (flagToSpace P) (flagToSpace_smooth P) (oddProduct C.datum)) := by
  rw [oddProduct, pullback_list_prod, pullback_list_prod, List.map_ofFn, List.map_ofFn,
    List.ofFn_eq_map]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  change baseClass P C (C.orbitComplement j) = pullback Prod.fst (fst_smooth P)
    (pullback (flagToSpace P) (flagToSpace_smooth P)
      (cartanPullback P (oddCharacter (C.datum.V j))))
  rw [C.factors j]
  rfl

theorem natCast_mul_eq_smul {A : Type*} [Ring A] [Algebra ℝ A] (n : ℕ) (y : A) :
    (n : A) * y = (n : ℝ) • y := by
  rw [← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

theorem signEq_smul {A : Type*} [Ring A] [Algebra ℝ A] {x y t : A} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (S : SignEq x ((n : A) * y)) (h : y = t) : ∃ ε : ℝ, ε ≠ 0 ∧ x = ε • t := by
  subst h
  rw [natCast_mul_eq_smul] at S
  rcases S with h | h
  · exact ⟨_, hn, h⟩
  · exact ⟨-(n : ℝ), neg_ne_zero.mpr hn, h.trans (neg_smul _ _).symm⟩

theorem smul_mul_pull {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] (p : B → A)
    (hmul : ∀ x y, p (x * y) = p x * p y) (a : ℝ) (J D : A) (c O ν : B)
    (ha : a • J = D * p c) : a • (J * p O * p ν) = D * p (c * O * ν) := by
  rw [← smul_mul_assoc, ← smul_mul_assoc, ha, hmul, hmul, mul_assoc, mul_assoc, mul_assoc]

set_option maxHeartbeats 4000000 in
/-- The pullback of the product of all odd characters under the twisted Weyl map. -/
theorem pullback_prod_eq (tcl : deRhamCohomology IT (TK P) dT)
    (ht : reCl (torusVolumeT P C) = DirectSum.of _ dT tcl)
    (hm : torusVolumeT P C ∈ realClosed (I := IT) (M := TK P)) :
    ∃ ε : ℝ, ε ≠ 0 ∧
      pullback (twistedWeylMap P).val (twistedWeyl_smooth P) (C.reps.map oddCharacter).prod =
        ε • (pullback Prod.snd (snd_smooth P) (DirectSum.of _ dT tcl) *
          pullback Prod.fst (fst_smooth P) (jacClass P C *
            pullback (flagToSpace P) (flagToSpace_smooth P) (oddProduct C.datum))) :=
  signEq_smul (2 ^ C.datum.count) (by positivity) (pullback_prod_twistedWeyl_signEq' P C)
    ((congrArg₂ (fun a b => a * b) (reCl_jac_torus P C tcl ht hm) (baseProd_eq P C)).trans
      ((mul_assoc _ _ _).trans (congrArg (fun b =>
        pullback Prod.snd (snd_smooth P) (DirectSum.of _ dT tcl) * b)
        (pullback_mul Prod.fst (fst_smooth P) _ _).symm)))

set_option maxHeartbeats 4000000 in
/-- The character identity and the comparison with the Chern–Weil character, multiplied by a
class pulled back from `X`. -/
theorem jac_mul_eq (a : ℝ)
    (ha : a • jacClass P C =
      reCl ((chF P (weylElt P) : Subring.center RF) : RF) *
        (reCl ((chF P (wch P C.datum.even) : Subring.center RF) : RF) -
          reCl ((chF P (wch P C.datum.odd) : Subring.center RF) : RF)))
    (ν : deRhamAlgebra IX X.M) :
    a • (jacClass P C * pullback (flagToSpace P) (flagToSpace_smooth P) (oddProduct C.datum) *
        pullback (flagToSpace P) (flagToSpace_smooth P) ν) =
      reCl ((chF P (weylElt P) : Subring.center RF) : RF) *
        pullback (flagToSpace P) (flagToSpace_smooth P) (detectionClass C.datum * ν) :=
  smul_mul_pull (pullback (flagToSpace P) (flagToSpace_smooth P))
    (pullback_mul (flagToSpace P) (flagToSpace_smooth P)) a _ _
    (coverCharacter P C.datum.even - coverCharacter P C.datum.odd) (oddProduct C.datum) ν
    (ha.trans (congrArg (fun b => reCl ((chF P (weylElt P) : Subring.center RF) : RF) * b)
      ((congrArg₂ (fun x y => x - y) (pullback_coverCharacter P C.datum.even).symm
        (pullback_coverCharacter P C.datum.odd).symm).trans
        (map_sub (pullback (flagToSpace P) (flagToSpace_smooth P)) _ _).symm)))

/-- The Euler constant of `G/T_K → X`: integrating `ch(Δ_K) · π^*z` over `G/T_K`, for a top
class `z` of `X`, is a nonzero multiple of the integral of `z`. -/
def EulerInput : Prop :=
  ∀ (oF : Manifold.Orientation IF (Flag P) (Fin dF))
    (oX : Manifold.Orientation IX X.M (Fin (finrank ℝ X.E))),
    ∃ w : ℝ, w ≠ 0 ∧ ∀ z : deRhamAlgebra IX X.M, (∀ k, k ≠ finrank ℝ X.E → z k = 0) →
      topInt oF (reCl ((chF P (weylElt P) : Subring.center RF) : RF) *
        pullback (flagToSpace P) (flagToSpace_smooth P) z) = w * topInt oX z

theorem unitAlt_ne_zero : unitAlt P ≠ 0 := fun h =>
  one_ne_zero ((rfl : (1 : ℝ) = unitAlt P Fin.elim0).trans
    (congrArg (fun β : P.group.E [⋀^Fin 0]→L[ℝ] ℝ => β Fin.elim0) h))

/-- `X` is orientable. -/
theorem exists_orientationX (P : Presentation X) :
    Nonempty (Manifold.Orientation IX X.M (Fin (finrank ℝ X.E))) := by
  obtain ⟨j, γ, hγ, hj, hne⟩ := exists_dual_descending P (unitAlt_descending P) (unitAlt_ne_zero P)
  obtain ⟨o, -⟩ := exists_orientation_integral_ne_zero hj.symm _ hne
  exact ⟨hj ▸ o⟩

/-- The algebra behind the main identity, for abstract rings and multiplicative maps. -/
theorem star_general {AN AF AX : Type*} [Ring AN] [Algebra ℝ AN] [Ring AF] [Algebra ℝ AF]
    [Ring AX] (f : AF → AN) (hf : ∀ x y, f (x * y) = f x * f y) (p : AX → AF)
    (tN : AN →ₗ[ℝ] ℝ) (tF : AF →ₗ[ℝ] ℝ) (U T : AN) (Jo D : AF) (δ : AX) (a c κ : ℝ)
    (hU : U = c • (T * f Jo)) (hκ : ∀ b, tN (T * f b) = κ * tF b)
    (hjac : ∀ ν, a • (Jo * p ν) = D * p (δ * ν)) (ν : AX) :
    a * tN (U * f (p ν)) = c * κ * tF (D * p (δ * ν)) := by
  rw [hU, smul_mul_assoc, mul_assoc, ← hf, map_smul, hκ, smul_eq_mul, ← hjac, map_smul,
    smul_eq_mul]
  ring

set_option maxHeartbeats 2000000 in
/-- Multiplying the pullback of a top class of `G` by a class of positive degree gives zero. -/
theorem pullback_twistedWeyl_mul_eq_zero
    (u : deRhamCohomology IG P.group.G (finrank ℝ P.group.E)) (j : ℕ) (hj : 0 < j)
    (y : deRhamCohomology IX X.M j) :
    pullback (twistedWeylMap P).val (twistedWeyl_smooth P)
        (DirectSum.of _ (finrank ℝ P.group.E) u) *
      pullback Prod.fst (fst_smooth P) (pullback (flagToSpace P) (flagToSpace_smooth P)
        (DirectSum.of _ j y)) = 0 := by
  have e1 : pullback (twistedWeylMap P).val (twistedWeyl_smooth P)
      (DirectSum.of _ (finrank ℝ P.group.E) u) = DirectSum.of _ (finrank ℝ P.group.E)
        (deRhamCohomology.map (twistedWeylMap P).val (twistedWeyl_smooth P) _ u) :=
    DirectSum.lmap_of _ _ _
  have e2 : pullback (flagToSpace P) (flagToSpace_smooth P) (DirectSum.of _ j y) =
      DirectSum.of _ j (deRhamCohomology.map (flagToSpace P) (flagToSpace_smooth P) j y) :=
    DirectSum.lmap_of _ _ _
  have e3 : pullback Prod.fst (fst_smooth P) (DirectSum.of _ j
      (deRhamCohomology.map (flagToSpace P) (flagToSpace_smooth P) j y)) = DirectSum.of _ j
        (deRhamCohomology.map Prod.fst (fst_smooth P) j
          (deRhamCohomology.map (flagToSpace P) (flagToSpace_smooth P) j y)) :=
    DirectSum.lmap_of _ _ _
  have hd := flagTorus_finrank P
  exact ((congrArg₂ (fun a b => a * b) e1 ((congrArg _ e2).trans e3)).trans
    (DirectSum.of_mul_of _ _)).trans (of_eq_zero_of_lt (by omega) _)

set_option maxHeartbeats 8000000 in
/-- The main identity relating integrals on `G/T_K × T_K` and on `G/T_K`. -/
theorem star_identity (oF : Manifold.Orientation IF (Flag P) (Fin dF))
    (oN : Manifold.Orientation IN (Flag P × TK P) (Fin dN))
    (u : deRhamCohomology IG P.group.G (finrank ℝ P.group.E)) (c : ℝ)
    (hid : DirectSum.of _ (finrank ℝ P.group.E) u = c • (C.reps.map oddCharacter).prod)
    (tcl : deRhamCohomology IT (TK P) dT) (ε : ℝ)
    (hprod : pullback (twistedWeylMap P).val (twistedWeyl_smooth P)
        (C.reps.map oddCharacter).prod =
      ε • (pullback Prod.snd (snd_smooth P) (DirectSum.of _ dT tcl) *
        pullback Prod.fst (fst_smooth P) (jacClass P C *
          pullback (flagToSpace P) (flagToSpace_smooth P) (oddProduct C.datum))))
    (a : ℝ)
    (hchar : a • jacClass P C =
      reCl ((chF P (weylElt P) : Subring.center RF) : RF) *
        (reCl ((chF P (wch P C.datum.even) : Subring.center RF) : RF) -
          reCl ((chF P (wch P C.datum.odd) : Subring.center RF) : RF)))
    (κ : ℝ)
    (hκ : ∀ b : deRhamAlgebra IF (Flag P),
      topInt oN (pullback Prod.snd (snd_smooth P) (DirectSum.of _ dT tcl) *
        pullback Prod.fst (fst_smooth P) b) = κ * topInt oF b)
    (ν : deRhamAlgebra IX X.M) :
    a * topInt oN (pullback (twistedWeylMap P).val (twistedWeyl_smooth P)
          (DirectSum.of _ (finrank ℝ P.group.E) u) *
        pullback Prod.fst (fst_smooth P) (pullback (flagToSpace P) (flagToSpace_smooth P) ν)) =
      c * ε * κ * topInt oF (reCl ((chF P (weylElt P) : Subring.center RF) : RF) *
        pullback (flagToSpace P) (flagToSpace_smooth P) (detectionClass C.datum * ν)) :=
  star_general (pullback Prod.fst (fst_smooth P)) (pullback_mul Prod.fst (fst_smooth P))
    (pullback (flagToSpace P) (flagToSpace_smooth P)) (topInt oN) (topInt oF)
    (pullback (twistedWeylMap P).val (twistedWeyl_smooth P)
      (DirectSum.of _ (finrank ℝ P.group.E) u))
    (pullback Prod.snd (snd_smooth P) (DirectSum.of _ dT tcl))
    (jacClass P C * pullback (flagToSpace P) (flagToSpace_smooth P) (oddProduct C.datum))
    (reCl ((chF P (weylElt P) : Subring.center RF) : RF)) (detectionClass C.datum) a (c * ε) κ
    ((congrArg (pullback (twistedWeylMap P).val (twistedWeyl_smooth P)) hid).trans
      ((map_smul (pullback (twistedWeylMap P).val (twistedWeyl_smooth P)) c _).trans
        ((congrArg (fun b => c • b) hprod).trans (smul_smul c ε _))))
    hκ (jac_mul_eq P C a hchar) ν

/-- The logical core of the degree argument, on `X` only. -/
theorem degree_tail (oX : Manifold.Orientation IX X.M (Fin (finrank ℝ X.E)))
    {δ : deRhamAlgebra IX X.M} (hδ : δ ∈ invClasses P)
    (Tz L : deRhamAlgebra IX X.M → ℝ) (w b : ℝ) (hw : w ≠ 0)
    (hT : ∀ z : deRhamAlgebra IX X.M, (∀ k, k ≠ finrank ℝ X.E → z k = 0) →
      Tz z = w * topInt oX z)
    (hL : ∀ ν, L ν = b * Tz (δ * ν)) (h1 : L 1 ≠ 0)
    (h0 : ∀ (j : ℕ) (y : deRhamCohomology IX X.M j), 0 < j → L (DirectSum.of _ j y) = 0) :
    ∃ (c : ℝ) (u : deRhamCohomology IX X.M (finrank ℝ X.E)), c ≠ 0 ∧ IsUnitTopClass u ∧
      δ = c • DirectSum.of _ (finrank ℝ X.E) u := by
  have hb : b ≠ 0 := fun hb0 => h1 (by rw [hL, hb0, zero_mul])
  have hlow : ∀ m, m < finrank ℝ X.E → δ m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hmn
      refine invClass_component_eq_zero P oX hδ m fun j γ hγ hmj => ?_
      have e := mul_of_eq_of_lowest hmj (fun k hk => ih k hk (by omega)) (descClass P γ hγ)
      have hz := h0 j (descClass P γ hγ) (by omega)
      rw [hL, e, hT _ (fun k hk => by
        rw [DirectSum.of_mul_of]
        exact DirectSum.of_eq_of_ne _ _ _ (by omega))] at hz
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb)).resolve_left hw
  have hpure : ∀ k, k ≠ finrank ℝ X.E → δ k = 0 := fun k hk =>
    (lt_or_gt_of_ne hk).elim (hlow k) fun hgt => deRham_eq_zero_of_lt hgt _
  have hne : topInt oX δ ≠ 0 := by
    intro h0'
    apply h1
    rw [hL, mul_one, hT _ hpure, h0', mul_zero, mul_zero]
  exact exists_unitTopClass_of_topInt_ne_zero oX hpure hne

set_option maxHeartbeats 8000000 in
/-- **Degree detection from the orientation identity**, given the Euler constant and an
orientation of the flag manifold. -/
theorem degreeDetecting_of_euler
    (oF : Manifold.Orientation IF (Flag P) (Fin dF))
    (hE : ∀ (oX : Manifold.Orientation IX X.M (Fin (finrank ℝ X.E))),
      ∃ w : ℝ, w ≠ 0 ∧ ∀ z : deRhamAlgebra IX X.M, (∀ k, k ≠ finrank ℝ X.E → z k = 0) →
        topInt oF (reCl ((chF P (weylElt P) : Subring.center RF) : RF) *
          pullback (flagToSpace P) (flagToSpace_smooth P) z) = w * topInt oX z)
    (h : FundamentalOrientationIdentity C.reps) : DegreeDetecting C.datum := by
  obtain ⟨c, u, hc, hu, hid⟩ := h
  obtain ⟨tcl, ht, hm⟩ := exists_torusClass P C
  obtain ⟨ε, hε, hprod⟩ := pullback_prod_eq P C tcl ht hm
  obtain ⟨a, ha, hchar⟩ := character_identity_classes P C
  obtain ⟨oX⟩ := exists_orientationX P
  have oN : Manifold.Orientation IN (Flag P × TK P) (Fin dN) := (flagTorus_finrank P).symm ▸ oN P
  obtain ⟨w, hw, hEu⟩ := hE oX
  obtain ⟨κ, hκ⟩ := exists_product_const P oF oN tcl
  exact degree_tail P oX (detectionClass_mem P C.datum)
    (fun z => topInt oF (reCl ((chF P (weylElt P) : Subring.center RF) : RF) *
      pullback (flagToSpace P) (flagToSpace_smooth P) z))
    (fun ν => a * topInt oN (pullback (twistedWeylMap P).val (twistedWeyl_smooth P)
        (DirectSum.of _ (finrank ℝ P.group.E) u) *
      pullback Prod.fst (fst_smooth P) (pullback (flagToSpace P) (flagToSpace_smooth P) ν)))
    w (c * ε * κ) hw hEu
    (fun ν => star_identity P C oF oN u c hid tcl ε hprod a hchar κ hκ ν)
    (mul_ne_zero ha (by
      rw [pullback_one, pullback_one, mul_one]
      exact topInt_pullback_twistedWeyl_ne_zero P oN hu))
    (fun j y hj => by
      rw [pullback_twistedWeyl_mul_eq_zero P u j hj y, map_zero, mul_zero])

end CartanDetection
