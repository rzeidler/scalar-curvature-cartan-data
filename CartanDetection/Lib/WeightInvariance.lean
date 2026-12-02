module
public import CartanDetection.Lib.WeightTransgression
public import CartanDetection.Lib.Construction
public import CartanDetection.Lib.FormAlgebraExtras

/-! The pullback of the odd character along the conjugation family `κ(gT,t) = g t g⁻¹` only
depends on the restriction of the representation to `T_K`, up to conjugation. In particular the
two representations of an involution orbit have the same pullback. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

/-- Closed forms differing by an exact form have the same class. -/
theorem closedClass_eq_of_exact {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ} {φ ψ : SmoothForm I M ℝ (k + 1)}
    (hφ : φ ∈ closedForms I M (k + 1)) (hψ : ψ ∈ closedForms I M (k + 1))
    (β : SmoothForm I M ℝ k) (h : φ - ψ = mextDerivₗ I k β) :
    closedClass φ = closedClass ψ := by
  rw [closedClass_of_mem hφ, closedClass_of_mem hψ, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff]
  rw [exactForms_succ]
  exact ⟨β, h.symm⟩

theorem sub_eq_of_add {G : Type*} [AddCommGroup G] {a a' T x x' : G} (h' : a' + T = x')
    (h : a + T = x) : a' - a = x' - x := by
  rw [← h', ← h, add_sub_add_right_eq_sub]

variable {X : SymmetricSpace} (P : Presentation X) (ρ ρ' : UnitaryRep P.group)
  (e : ρ.V ≃L[ℂ] ρ'.V) (he : ∀ (t : TK P) (v : ρ.V), e (ρ.act (t : P.group.G) v) =
    ρ'.act (t : P.group.G) (e v))

local notation "IT" => model (WeylBlock.torusModel P)
local notation "IGT" => groupTorusModel P
local notation "A" => ρ.V →L[ℂ] ρ.V
local notation "A'" => ρ'.V →L[ℂ] ρ'.V

include he

theorem torusHom_conj (t : TK P) : torusHom P ρ' t = conjEnd e (torusHom P ρ t) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [conjEnd_apply]
  change ρ'.act (t : P.group.G) x = e (ρ.act (t : P.group.G) (e.symm x))
  rw [he, ContinuousLinearEquiv.apply_symm_apply]

theorem repD_conj (u : P.group.E) (hu : u ∈ torusLie P) :
    repD ρ' u = conjEnd e (repD ρ u) := by
  rw [torusLie_eq_range] at hu
  obtain ⟨w, rfl⟩ := hu
  have hf : (torusHom P ρ' : TK P → A') = conjEnd e ∘ torusHom P ρ :=
    funext fun t => torusHom_conj P ρ ρ' e he t
  have h1 := mfderiv_comp_apply_of_eq (I := IT) (I' := 𝓘(ℝ, A)) (I'' := 𝓘(ℝ, A'))
    (g := conjEnd e) (f := torusHom P ρ) 1
    ((ContinuousLinearMap.contMDiff (n := ∞) (conjEnd e)).mdifferentiable (by simp) _)
    ((torusHom_smooth P ρ).mdifferentiable (by simp) _) rfl w
  rw [← hf, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
  exact (repD_torusIncl P ρ' w).symm.trans (h1.trans (congrArg (conjEnd e) (repD_torusIncl P ρ w)))

theorem omT_conj : omT P ρ' = SmoothForm.mapCoeff (conjEnd e) (omT P ρ) := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact (omT_val P x v).elim fun u hu => (hu.2 ρ').trans
    ((repD_conj P ρ ρ' e he u hu.1).trans
      ((congrArg (conjEnd e) (hu.2 ρ)).symm.trans (mapCoeff_apply' _ _ x v).symm))

theorem bT_conj : bT P ρ' = SmoothForm.mapCoeff (conjEnd e) (bT P ρ) := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact (bT_val P x v).elim fun u hu => (hu.2 ρ').trans
    ((repD_conj P ρ ρ' e he u hu.1).trans
      ((congrArg (conjEnd e) (hu.2 ρ)).symm.trans (mapCoeff_apply' _ _ x v).symm))

set_option maxHeartbeats 2000000 in
theorem weightForm_conj (k : ℕ) : weightForm P ρ' k = weightForm P ρ k := by
  have hb : conn (bT P ρ') = mapAlg (conjEnd e) (conjEnd_mul e) (conjEnd_one e) (conn (bT P ρ)) :=
    (congrArg conn (bT_conj P ρ ρ' e he)).trans (mapAlg_hom _ _ _ 1 _).symm
  have ho : conn (omT P ρ') =
      mapAlg (conjEnd e) (conjEnd_mul e) (conjEnd_one e) (conn (omT P ρ)) :=
    (congrArg conn (omT_conj P ρ ρ' e he)).trans (mapAlg_hom _ _ _ 1 _).symm
  have h : conn (bT P ρ') * GradedDifferential.curv dAlg (conn (omT P ρ')) ^ k =
      mapAlg (conjEnd e) (conjEnd_mul e) (conjEnd_one e)
        (conn (bT P ρ) * GradedDifferential.curv dAlg (conn (omT P ρ)) ^ k) := by
    rw [hb, ho, map_mul, map_pow, GradedDifferential.curv, GradedDifferential.curv, map_add,
      map_mul, mapAlg_dAlg]
  rw [weightForm, h, trAlg_mapAlg _ _ _ (trC_conjEnd e)]
  rfl

set_option maxHeartbeats 2000000 in
theorem shiftTrace_conj (k : ℕ) : shiftTrace P ρ' k = shiftTrace P ρ k := by
  apply SmoothForm.mpullback_injective_of_surjective (flagProj_smooth P) (flagProj_surjective P)
    ((flagProj_submersion P).surjective_mfderiv (by simp))
  rw [mpullback_shiftTrace, mpullback_shiftTrace, weightForm_conj P ρ ρ' e he]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem closedClass_gaugeN_conj (k : ℕ) :
    closedClass (oddChernForm (gaugeN P ρ') (gaugeNi P ρ') k) =
      closedClass (oddChernForm (gaugeN P ρ) (gaugeNi P ρ) k) :=
  (oddChernForm_gaugeN_exact P ρ' k).elim fun β' h' =>
    (oddChernForm_gaugeN_exact P ρ k).elim fun β h =>
      closedClass_eq_of_exact
        (oddChernForm_closed _ _ (gaugeNi_mul P ρ') (gaugeN_mul P ρ') k)
        (oddChernForm_closed _ _ (gaugeNi_mul P ρ) (gaugeN_mul P ρ) k) (β' - β)
        ((sub_eq_of_add ((congrArg (fun z => oddChernForm (gaugeN P ρ') (gaugeNi P ρ') k +
          SmoothForm.mapCoeff (reMul (evenCoefficient (k + 1))) (((k + 1 : ℕ) : ℝ) • z))
            (shiftTrace_conj P ρ ρ' e he k)).symm.trans h') h).trans
          (map_sub (mextDerivₗ (flagTorusModel P) (2 * k)) β' β).symm)

set_option maxHeartbeats 4000000 in
theorem oddChernClass_gaugeN_conj :
    oddChernClass (gaugeN P ρ') (gaugeNi P ρ') = oddChernClass (gaugeN P ρ) (gaugeNi P ρ) :=
  (oddChernClass_eq _ _ _ le_rfl).trans ((Finset.sum_congr rfl fun k _ =>
    congrArg _ (closedClass_gaugeN_conj P ρ ρ' e he k)).trans (oddChernClass_eq _ _ _ le_rfl).symm)

set_option maxHeartbeats 4000000 in
/-- The class `κ^* ch^odd(ρ)` only depends on the restriction of `ρ` to `T_K`. -/
theorem pullback_conjFamily_of_torus_intertwiner :
    pullback (conjFamily P) (conjFamily_smooth P) (oddCharacter ρ') =
      pullback (conjFamily P) (conjFamily_smooth P) (oddCharacter ρ) :=
  (pullback_oddCharacter ρ' (conjFamily P) (conjFamily_smooth P)).trans
    ((oddChernClass_gaugeN_conj P ρ ρ' e he).trans
      (pullback_oddCharacter ρ (conjFamily P) (conjFamily_smooth P)).symm)

omit he

set_option maxHeartbeats 4000000 in
/-- The two representations of an involution orbit have the same pullback along the conjugation
family. -/
theorem pullback_conjFamily_swap (C : Construction P) (i : Fin C.reps.length) :
    pullback (conjFamily P) (conjFamily_smooth P) (oddCharacter (C.reps.get (C.swap i))) =
      pullback (conjFamily P) (conjFamily_smooth P) (oddCharacter (C.reps.get i)) := by
  obtain ⟨e, he⟩ := C.swap_equiv i
  exact pullback_conjFamily_of_torus_intertwiner P (C.reps.get i) (C.reps.get (C.swap i)) e
    fun t v => (congrArg (fun g => e ((C.reps.get i).act g v)) (isotropyTorus_fixed P t)).symm.trans
      (he (t : P.group.G) v)

end CartanDetection
