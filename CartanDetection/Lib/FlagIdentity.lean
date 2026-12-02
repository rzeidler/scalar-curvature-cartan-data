module
public import CartanDetection.Lib.CharacterForms
public import CartanDetection.Lib.FlagChern

/-! The character identity on the flag manifold `G/T_K`, as an identity of real closed forms
and of de Rham classes: `a · [det(C_{j,l})] = [ch(Δ_K)] · ([ch(W⁰)] - [ch(W¹)])` with a real
constant `a ≠ 0`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem hom_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (k : ℕ) (r : ℝ) (φ : SmoothForm I M (V →L[ℂ] V) k) : hom k (r • φ) = r • hom k φ :=
  (DirectSum.lof ℝ ℕ (fun k => EndForms I M V k) k).map_smul r φ

theorem smul_mul_formAlg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (r : ℝ) (a b : FormAlg I M V) : (r • a) * b = r • (a * b) := by
  induction a using DirectSum.induction_on with
  | zero => rw [smul_zero, zero_mul, smul_zero]
  | add a a' ha ha' => rw [smul_add, add_mul, add_mul, smul_add, ha, ha']
  | of i φ =>
    induction b using DirectSum.induction_on with
    | zero => rw [mul_zero, mul_zero, smul_zero]
    | add b b' hb hb' => rw [mul_add, mul_add, smul_add, hb, hb']
    | of j ψ =>
      exact ((congrArg (fun a => a * hom j ψ) (hom_smul i r φ).symm).trans
        ((hom_mul_hom (r • φ) ψ).trans ((congrArg (hom (i + j))
          (LinearMap.map_smul₂ (SmoothForm.wedgeWith mulR) r φ ψ)).trans
          (hom_smul (i + j) r _)))).trans (congrArg (fun a => r • a) (hom_mul_hom φ ψ).symm)

theorem cst_real_eq_smul (r : ℝ) : cst I M (r : ℂ) = r • (1 : FormAlg I M ℂ) := by
  refine (congrArg (hom 0) (Subtype.ext (funext fun x =>
    ContinuousAlternatingMap.ext fun v => ?_))).trans
    (hom_smul 0 r (oneForm : SmoothForm I M (ℂ →L[ℂ] ℂ) 0))
  rw [ofFunction_apply']
  change cplxEnd (r : ℂ) = r • (oneForm : SmoothForm I M (ℂ →L[ℂ] ℂ) 0).1 x v
  rw [oneForm_apply]
  refine ContinuousLinearMap.ext_ring ?_
  rw [cplxEnd_apply]
  simp

theorem cst_real_mul (r : ℝ) (z : FormAlg I M ℂ) : cst I M (r : ℂ) * z = r • z := by
  rw [cst_real_eq_smul, smul_mul_formAlg, one_mul]

variable [FiniteDimensional ℝ E]

theorem closedClass_smul {n : ℕ} (r : ℝ) {φ : SmoothForm I M ℝ n} (h : φ ∈ closedForms I M n) :
    closedClass (r • φ) = r • closedClass φ := by
  rw [closedClass_of_mem h, closedClass_of_mem ((closedForms I M n).smul_mem r h), ← map_smul]
  rfl

theorem reCl_smul (r : ℝ) {z : FormAlg I M ℂ} (hz : z ∈ realClosed) :
    reCl (r • z) = r • reCl z := by
  rw [reCl, reCl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc := reC_component_closed hz.2 n
  have h1 : SmoothForm.mapCoeff reC ((r • z) n) = r • SmoothForm.mapCoeff reC (z n) :=
    (congrArg (SmoothForm.mapCoeff reC) (DirectSum.smul_apply r z n)).trans
      (LinearMap.map_smul (SmoothForm.mapCoeff (I := I) (M := M) (k := n) reC) r (z n))
  rw [h1, closedClass_smul r hc]
  exact DirectSum.of_smul ℝ n r _

theorem reCl_cst_mul (r : ℝ) {z : FormAlg I M ℂ} (hz : z ∈ realClosed) :
    reCl (cst I M (r : ℂ) * z) = r • reCl z := by
  rw [cst_real_mul, reCl_smul r hz]

theorem reCl_sub {a b : FormAlg I M ℂ} (ha : a ∈ realClosed) (hb : b ∈ realClosed) :
    reCl (a - b) = reCl a - reCl b :=
  eq_sub_of_add_eq ((reCl_add (Subring.sub_mem _ ha hb) hb).symm.trans
    (congrArg reCl (sub_add_cancel a b)))

omit [FiniteDimensional ℝ E] in
/-- A complex proportionality constant between real elements can be taken real. -/
theorem exists_real_const {D E' : FormAlg I M ℂ} (hD : conjAlg D = D) (hE : conjAlg E' = E')
    {c : ℂ} (hc : c ≠ 0) (h : cst I M c * D = E') :
    ∃ a : ℝ, a ≠ 0 ∧ cst I M (a : ℂ) * D = E' := by
  have h' := congrArg conjAlg h
  rw [map_mul, hD, hE, conjAlg_cst] at h'
  by_cases hi : c.im = 0
  · have hcr : c = (c.re : ℂ) := Complex.ext rfl (by simpa using hi)
    refine ⟨c.re, fun h0 => hc (by rw [hcr, h0, Complex.ofReal_zero]), ?_⟩
    rw [← hcr]
    exact h
  · have hne : c - starRingEnd ℂ c ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      exact hi (by linarith)
    have h0 : cst I M (c - starRingEnd ℂ c) * D = 0 := by
      rw [map_sub, sub_mul, h, h', sub_self]
    have hD0 : D = 0 := by
      have := congrArg (fun z => cst I M (c - starRingEnd ℂ c)⁻¹ * z) h0
      simp only [mul_zero] at this
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at this
    refine ⟨1, one_ne_zero, ?_⟩
    rw [← h, hD0, mul_zero, mul_zero]

end General

variable {X : SymmetricSpace} (P : Presentation X) (C : Construction P)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "RG" => FormAlg IG P.group.G ℂ
local notation "RF" => FormAlg IF (Flag P) ℂ
local notation "AT" => AddMonoidAlgebra ℂ (Module.Dual ℝ (torusLie P))

attribute [local instance] centerAlgebra cenAlgebra

set_option maxHeartbeats 2000000 in
/-- `det(C_{j,l})` on the flag manifold is the Chern character of the determinant of formal
exponential sums. -/
theorem flagJacobian_det_eq_chF :
    ((flagJacobian P C).det : RF) = ((chF P (jacAlg P C).det : Subring.center RF) : RF) :=
  pullMk_injective P ((pull_det_flagJacobian P C).trans (pull_chF P _).symm)

theorem single_one_mem_realSums (μ : Module.Dual ℝ (torusLie P)) :
    AddMonoidAlgebra.single μ (1 : ℂ) ∈ realSums P := by
  have h := single_mem_realSums P μ 1
  rwa [Complex.ofReal_one] at h

theorem jacEntry_mem_realSums (ρ : UnitaryRep P.group) (l : Fin (finrank ℝ (torusLie P))) :
    jacEntry P ρ l ∈ realSums P :=
  Subring.sum_mem _ fun _ _ => single_mem_realSums P _ _

theorem jacAlg_det_mem_realSums : (jacAlg P C).det ∈ realSums P := by
  rw [Matrix.det_apply']
  exact Subring.sum_mem _ fun σ _ => Subring.mul_mem _ (intCast_mem _ _)
    (Subring.prod_mem _ fun i _ => jacEntry_mem_realSums P _ _)

theorem weylElt_mem_realSums : weylElt P ∈ realSums P :=
  Subring.prod_mem _ fun _ _ => Subring.sub_mem _ (single_one_mem_realSums P _)
    (single_one_mem_realSums P _)

theorem wch_mem_realSums (W : UnitaryRep (spinCover P).H) : wch P W ∈ realSums P :=
  Subring.sum_mem _ fun _ _ => single_one_mem_realSums P _

/-- The class of `det(C_{j,l})` on the flag manifold. -/
def jacClass : deRhamAlgebra IF (Flag P) := reCl ((flagJacobian P C).det : RF)

theorem flagJacobian_det_mem_realClosed :
    ((flagJacobian P C).det : RF) ∈ realClosed (I := IF) (M := Flag P) := by
  rw [flagJacobian_det_eq_chF]
  exact chF_mem_realClosed P (jacAlg_det_mem_realSums P C)

set_option maxHeartbeats 2000000 in
/-- The character identity on the flag manifold, with a complex constant. -/
theorem character_identity_flag :
    ∃ c : ℂ, c ≠ 0 ∧ cst IF (Flag P) c * ((flagJacobian P C).det : RF) =
      ((chF P (weylElt P * (wch P C.datum.even - wch P C.datum.odd)) : Subring.center RF) : RF) := by
  obtain ⟨c, hc, h⟩ := character_identity_forms P C
  have e : ((chHom P (weylElt P * (wch P C.datum.even - wch P C.datum.odd)) :
      Subring.center RG) : RG) =
      ((chHom P (weylElt P) * (chHom P (wch P C.datum.even) - chHom P (wch P C.datum.odd)) :
        Subring.center RG) : RG) := congrArg Subtype.val ((map_mul (chHom P) _ _).trans
      (congrArg (fun t => chHom P (weylElt P) * t) (map_sub (chHom P) _ _)))
  exact ⟨c, hc, pullMk_injective P
    ((map_mul (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _ _).trans
      ((congrArg (fun a => a * pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        ((flagJacobian P C).det : RF)) (pull_cst P c)).trans
        (h.trans (e.symm.trans (pull_chF P _).symm))))⟩

set_option maxHeartbeats 4000000 in
/-- The character identity on the flag manifold, with a real constant. -/
theorem character_identity_flag_real :
    ∃ a : ℝ, a ≠ 0 ∧ cst IF (Flag P) (a : ℂ) * ((flagJacobian P C).det : RF) =
      ((chF P (weylElt P * (wch P C.datum.even - wch P C.datum.odd)) : Subring.center RF) : RF) := by
  obtain ⟨c, hc, h⟩ := character_identity_flag P C
  exact exists_real_const (flagJacobian_det_mem_realClosed P C).1
    (chF_mem_realClosed P (Subring.mul_mem _ (weylElt_mem_realSums P)
      (Subring.sub_mem _ (wch_mem_realSums P _) (wch_mem_realSums P _)))).1 hc h

set_option maxHeartbeats 4000000 in
/-- **The character identity in the cohomology of the flag manifold.** -/
theorem character_identity_classes :
    ∃ a : ℝ, a ≠ 0 ∧ a • jacClass P C =
      reCl ((chF P (weylElt P) : Subring.center RF) : RF) *
        (reCl ((chF P (wch P C.datum.even) : Subring.center RF) : RF) -
          reCl ((chF P (wch P C.datum.odd) : Subring.center RF) : RF)) := by
  obtain ⟨a, ha, h⟩ := character_identity_flag_real P C
  have h0 := chF_mem_realClosed P (wch_mem_realSums P C.datum.even)
  have h1 := chF_mem_realClosed P (wch_mem_realSums P C.datum.odd)
  have hΔ := chF_mem_realClosed P (weylElt_mem_realSums P)
  have e : ((chF P (weylElt P * (wch P C.datum.even - wch P C.datum.odd)) :
      Subring.center RF) : RF) =
      ((chF P (weylElt P) : Subring.center RF) : RF) *
        (((chF P (wch P C.datum.even) : Subring.center RF) : RF) -
          ((chF P (wch P C.datum.odd) : Subring.center RF) : RF)) :=
    congrArg Subtype.val ((map_mul (chF P) _ _).trans
      (congrArg (fun t => chF P (weylElt P) * t) (map_sub (chF P) _ _)))
  exact ⟨a, ha, (reCl_cst_mul a (flagJacobian_det_mem_realClosed P C)).symm.trans
    ((congrArg reCl (h.trans e)).trans ((reCl_mul hΔ (Subring.sub_mem _ h0 h1)).trans
      (congrArg (fun t => reCl ((chF P (weylElt P) : Subring.center RF) : RF) * t)
        (reCl_sub h0 h1))))⟩

end CartanDetection
