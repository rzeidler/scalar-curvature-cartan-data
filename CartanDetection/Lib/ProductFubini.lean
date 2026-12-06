module
public import CartanDetection.Lib.DegreeAssembly
public import CartanDetection.Lib.EulerConstant

/-! A nonvanishing statement on `G/T_K × T_K`: the torus class `[ϑ^1 ⋯ ϑ^s]` pulled back along the
second projection, times the pullback of a suitable top class of `G/T_K` along the first
projection, has nonzero top integral. The representing form is the wedge of the pulled-back torus
one-forms with the pullback of a nowhere vanishing top form of `G/T_K`, which vanishes nowhere. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

section PFubWedge
universe u
variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The product of `n` complexified real one-forms with a complexified real `m`-form is the
complexification of a real form, which is nonzero along every map carrying a frame dual to the
one-forms and vectors killed by the one-forms on which the `m`-form is nonzero. -/
theorem pfub_exists_wedge_mul (n : ℕ) (a : Fin n → SmoothForm I M ℝ 1) {m : ℕ}
    (ψ : SmoothForm I M ℝ m) :
    ∃ k, k = n + m ∧ ∃ τ : SmoothForm I M ℝ k,
      (List.ofFn fun i => (cx 1 (a i) : FormAlg I M ℂ)).prod * cx m ψ = cx k τ ∧
      ∀ (x : M) (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
        (A : F →L[ℝ] TangentSpace I x),
        (∃ (e : Fin n → F) (w : Fin m → F),
          (∀ i j, (a i).1 x (fun _ => A (e j)) = if i = j then 1 else 0) ∧
          (∀ i l, (a i).1 x (fun _ => A (w l)) = 0) ∧
          ψ.1 x (fun l => A (w l)) ≠ 0) →
        (τ.1 x).compContinuousLinearMap A ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨m, by omega, ψ, ?_, ?_⟩
    · rw [List.ofFn_zero, List.prod_nil, one_mul]
    · rintro x F _ _ A ⟨e, w, -, -, hw⟩ h
      exact hw (DFunLike.congr_fun h w)
  | succ n ih =>
    obtain ⟨k, hk, τ, hprod, hne⟩ := ih (fun i => a i.succ)
    refine ⟨1 + k, by omega, SmoothForm.wedge (a 0) τ, ?_, ?_⟩
    · rw [List.ofFn_succ, List.prod_cons, mul_assoc, hprod]
      exact (cx_wedge (a 0) τ).symm
    · rintro x F _ _ A ⟨e, w, haa, haw, hw⟩
      let N₁ := covKer (((a 0).1 x).compContinuousLinearMap A)
      have mem₁ (u : F) (hu : (a 0).1 x (fun _ => A u) = 0) : u ∈ N₁ := (mem_covKer _ u).2 hu
      refine wedge_comp_ne_zero (a 0) τ x A (e 0) ((haa 0 0).trans (ite_eq_left rfl)) ?_
      have he₁ (j : Fin n) : (a 0).1 x (fun _ => A (e j.succ)) = 0 :=
        (haa 0 j.succ).trans (ite_eq_right (Fin.succ_ne_zero j).symm)
      refine hne x N₁ (A.comp N₁.subtypeL)
        ⟨fun j => ⟨e j.succ, mem₁ _ (he₁ j)⟩, fun l => ⟨w l, mem₁ _ (haw 0 l)⟩,
          fun i j => ?_, fun i l => haw i.succ l, hw⟩
      refine (haa i.succ j.succ).trans ?_
      simp only [Fin.succ_inj]

end PFubWedge

variable {X : SymmetricSpace} (P : Presentation X) (C : Construction P)

local notation "IF" => model (FlagManifold.E P)
local notation "IT" => model (WeylBlock.torusModel P)
local notation "IN" => flagTorusModel P
local notation "dF" => finrank ℝ (FlagManifold.E P)
local notation "dT" => finrank ℝ (WeylBlock.torusModel P)
local notation "dN" => finrank ℝ (FlagManifold.E P × WeylBlock.torusModel P)

set_option maxHeartbeats 4000000 in
/-- The product of the pulled-back torus factor with the pulled-back complexification of a top
form `φ` of `G/T_K` is the complexification of a real top form, nowhere vanishing if `φ` is. -/
theorem pfub_product_form (φF : SmoothForm IF (Flag P) ℝ dF) :
    ∃ k, dN = k ∧ ∃ τ : SmoothForm IN (Flag P × TK P) ℝ k,
      pullAlg Prod.snd (snd_smooth P) (torusVolumeT P C) *
        pullAlg Prod.fst (fst_smooth P) (cx dF φF) = cx k τ ∧
      ((∀ x, φF.1 x ≠ 0) → ∀ p, τ.1 p ≠ 0) := by
  obtain ⟨k, hk, τ, hprod, hne⟩ := pfub_exists_wedge_mul (I := IN) (M := Flag P × TK P)
    (representativeIndices C.orbitComplement).length
    (fun l => SmoothForm.mpullback Prod.snd (snd_smooth P) (thetaR P (l.cast C.orbitRank)))
    (SmoothForm.mpullback Prod.fst (fst_smooth P) φF)
  refine ⟨k, ?_, τ, ?_, ?_⟩
  · have h1 := C.orbitRank
    have h2 := torusModel_finrank P
    rw [hk, Module.finrank_prod]
    omega
  · refine Eq.trans (congrArg₂ (fun a b => a * b) ?_ (pullAlg_cx _ _ _ _)) hprod
    refine (map_list_prod _ _).trans ?_
    rw [List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun l =>
      (congrArg _ (XT_eq_cx P _)).trans (pullAlg_cx _ _ _ _)))
  · intro hφF p h0
    obtain ⟨x, t⟩ := p
    obtain ⟨w₀, hw₀⟩ : ∃ w, φF.1 x w ≠ 0 := by
      by_contra hc
      exact hφF x (ContinuousAlternatingMap.ext fun w => not_not.mp fun hw => hc ⟨w, hw⟩)
    have hex : ∀ j : Fin (finrank ℝ (torusLie P)), ∃ u : WeylBlock.torusModel P,
        torusIncl P u = ((torusBasis P j : torusLie P) : P.group.E) := fun j =>
      (torusLie_eq_range P).le (torusBasis P j).2
    choose e he using hex
    refine hne (x, t) (FlagManifold.E P × WeylBlock.torusModel P) (ContinuousLinearMap.id ℝ _)
      ⟨fun j => (0, leftExp IT (TK P) t (e (j.cast C.orbitRank))), fun l => (w₀ l, 0),
        fun i j => ?_, fun i l => ?_, ?_⟩ ?_
    · rw [SmoothForm.mpullback_apply]
      simp only [mfderiv_snd]
      refine (thetaR_leftExp P _ t _).trans ?_
      rw [he, torusCoord_basis]
      simp only [Fin.cast_inj]
    · rw [SmoothForm.mpullback_apply]
      simp only [mfderiv_snd]
      exact ((thetaR P _).1 t).map_zero
    · rw [SmoothForm.mpullback_apply]
      simp only [mfderiv_fst]
      exact hw₀
    · rw [h0]
      rfl

set_option maxHeartbeats 1000000 in
/-- `G/T_K` carries a nowhere vanishing top form. -/
theorem pfub_exists_flag_form : ∃ φF : SmoothForm IF (Flag P) ℝ dF, ∀ x, φF.1 x ≠ 0 :=
  (exists_flag_top P).elim fun _ h => ⟨_, h.2⟩

set_option maxHeartbeats 4000000 in
/-- The torus class of `exists_torusClass`, together with a top class of `G/T_K` whose product
with it has nonzero top integral on `G/T_K × T_K`. -/
theorem exists_torusClass_nondegenerate (oF : Manifold.Orientation IF (Flag P) (Fin dF))
    (oN : Manifold.Orientation IN (Flag P × TK P) (Fin dN)) :
    ∃ tcl : deRhamCohomology IT (TK P) dT,
      reCl (torusVolumeT P C) = DirectSum.of _ dT tcl ∧
      torusVolumeT P C ∈ realClosed (I := IT) (M := TK P) ∧
      ∃ b : deRhamAlgebra IF (Flag P), topInt oF b ≠ 0 ∧
        topInt oN (pullback Prod.snd (snd_smooth P) (DirectSum.of _ dT tcl) *
          pullback Prod.fst (fst_smooth P) b) ≠ 0 := by
  obtain ⟨tcl, ht, hm⟩ := exists_torusClass P C
  obtain ⟨φF, hφF⟩ := pfub_exists_flag_form P
  have hN := pfub_product_form P C φF
  obtain ⟨k, hN⟩ := hN
  obtain ⟨hk, hN⟩ := hN
  obtain ⟨τ, hN⟩ := hN
  obtain ⟨hprod, hne⟩ := hN
  have hcF := mem_closedForms_of_finrank_le (I := IF) (M := Flag P) le_rfl φF
  have hcN := mem_closedForms_of_finrank_le (I := IN) (M := Flag P × TK P) hk.le τ
  refine ⟨tcl, ht, hm, DirectSum.of _ dF (closedClass φF), ?_, ?_⟩
  · obtain ⟨o, ho⟩ := exists_orientation_integral_ne_zero rfl φF hφF
    exact topInt_ne_zero_of_integral_ne_zero oF rfl o φF hcF ho
  · have hcl : pullback Prod.snd (snd_smooth P) (DirectSum.of _ dT tcl) *
        pullback Prod.fst (fst_smooth P) (DirectSum.of _ dF (closedClass φF)) =
        DirectSum.of _ k (closedClass τ) := by
      have hcxF := cx_mem_realClosed hcF
      exact (congrArg₂ (fun a b => a * b)
        ((congrArg (pullback Prod.snd (snd_smooth P)) ht.symm).trans
          (reCl_pullAlg _ _ hm).symm)
        ((congrArg (pullback Prod.fst (fst_smooth P)) (reCl_cx hcF).symm).trans
          (reCl_pullAlg _ _ hcxF).symm)).trans
        ((reCl_mul (pullAlg_mem_realClosed _ _ hm) (pullAlg_mem_realClosed _ _ hcxF)).symm.trans
          ((congrArg reCl hprod).trans (reCl_cx hcN)))
    refine (congrArg (topInt oN) hcl).trans_ne ?_
    have hex := exists_orientation_integral_ne_zero hk τ (hne hφF)
    exact hex.elim fun o ho => topInt_ne_zero_of_integral_ne_zero oN hk o τ hcN ho

end CartanDetection
