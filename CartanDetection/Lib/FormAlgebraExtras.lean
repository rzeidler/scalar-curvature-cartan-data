module
public import CartanDetection.Lib.FormAlgebra
public import CartanDetection.Lib.OddChernCalculus

/-! Two further tools in the ring of endomorphism-valued forms: forms with pointwise commuting
values supercommute, and a multiplicative coefficient map induces a ring homomorphism commuting
with the exterior derivative. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### Supercommutation -/

theorem hom_mul_of_commute {k l : ℕ} (φ : SmoothForm I M (V →L[ℂ] V) k)
    (ψ : SmoothForm I M (V →L[ℂ] V) l)
    (hc : ∀ x v w, φ.1 x v * ψ.1 x w = ψ.1 x w * φ.1 x v) :
    hom k φ * hom l ψ = hom (l + k) ((-1 : ℝ) ^ (k * l) • SmoothForm.wedgeWith mulR ψ φ) := by
  rw [hom_mul_hom]
  refine hom_eq_of_sim (Sim.of_apply (Nat.add_comm k l) fun x v => ?_)
  change (-1 : ℝ) ^ (k * l) • (SmoothForm.wedgeWith mulR ψ φ).1 x v = _
  rw [SmoothForm.wedgeWith_flip, smul_smul, mul_comm l k, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_smul, SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  exact (hc x _ _).symm

theorem hom_anticomm_of_commute {k l : ℕ} (hk : Odd k) (hl : Odd l)
    (φ : SmoothForm I M (V →L[ℂ] V) k) (ψ : SmoothForm I M (V →L[ℂ] V) l)
    (hc : ∀ x v w, φ.1 x v * ψ.1 x w = ψ.1 x w * φ.1 x v) :
    hom k φ * hom l ψ = -(hom l ψ * hom k φ) := by
  rw [hom_mul_of_commute φ ψ hc, (hk.mul hl).neg_one_pow, hom_mul_hom, ← hom_neg]
  congr 1
  module

theorem hom_comm_of_commute {k l : ℕ} (hkl : Even (k * l))
    (φ : SmoothForm I M (V →L[ℂ] V) k) (ψ : SmoothForm I M (V →L[ℂ] V) l)
    (hc : ∀ x v w, φ.1 x v * ψ.1 x w = ψ.1 x w * φ.1 x v) :
    hom k φ * hom l ψ = hom l ψ * hom k φ := by
  rw [hom_mul_of_commute φ ψ hc, hkl.neg_one_pow, one_smul, hom_mul_hom]

/-! ### Multiplicative coefficient maps -/

section CoeffMap
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
variable (Φ : (V →L[ℂ] V) →L[ℝ] (V' →L[ℂ] V')) (hmul : ∀ a b, Φ a * Φ b = Φ (a * b))
  (hone : Φ 1 = 1)

include hmul in
theorem mapAlg_mul_aux {i j : ℕ} (a : SmoothForm I M (V →L[ℂ] V) i)
    (b : SmoothForm I M (V →L[ℂ] V) j) :
    hom (i + j) (SmoothForm.mapCoeff Φ (SmoothForm.wedgeWith (mulR (V := V)) a b)) =
      hom i (SmoothForm.mapCoeff Φ a) * hom j (SmoothForm.mapCoeff Φ b) := by
  rw [hom_mul_hom, wedgeWith_mapCoeff_of (mulR (V := V')) (mulR (V := V)) Φ Φ Φ hmul]

include hone in
theorem mapCoeff_oneForm :
    SmoothForm.mapCoeff Φ (oneForm (I := I) (M := M) (V := V)) = oneForm := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', oneForm_apply, oneForm_apply, hone]

/-- The ring homomorphism induced by a multiplicative unital coefficient map. -/
def mapAlg : FormAlg I M V →+* FormAlg I M V' :=
  DirectSum.toSemiring
    (fun k => (DirectSum.of (EndForms I M V') k).comp
      (SmoothForm.mapCoeff (I := I) (M := M) (k := k) Φ).toAddMonoidHom)
    (congrArg (hom 0) (mapCoeff_oneForm Φ hone))
    (fun a b => mapAlg_mul_aux Φ hmul a b)

theorem mapAlg_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    mapAlg Φ hmul hone (hom k φ) = hom k (SmoothForm.mapCoeff Φ φ) :=
  DirectSum.toSemiring_of _ _ _ _ _

theorem mapAlg_dAlg (a : FormAlg I M V) :
    mapAlg Φ hmul hone (dAlg a) = dAlg (mapAlg Φ hmul hone a) := by
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | of k φ =>
    exact ((congrArg (mapAlg Φ hmul hone) (dAlg_hom k φ)).trans (mapAlg_hom Φ hmul hone _ _)).trans
      (((congrArg dAlg (mapAlg_hom Φ hmul hone k φ)).trans (dAlg_hom _ _)).trans
        (congrArg _ (SmoothForm.mextDerivₗ_mapCoeff Φ φ))).symm

theorem trAlg_mapAlg_hom (htr : ∀ a, trC (Φ a) = trC a) (k : ℕ)
    (φ : SmoothForm I M (V →L[ℂ] V) k) :
    trAlg (mapAlg Φ hmul hone (hom k φ)) = trAlg (hom k φ) := by
  rw [mapAlg_hom, trAlg_hom, trAlg_hom]
  congr 1
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', mapCoeff_apply', mapCoeff_apply', htr]

theorem trAlg_mapAlg (htr : ∀ a, trC (Φ a) = trC a) (a : FormAlg I M V) :
    trAlg (mapAlg Φ hmul hone a) = trAlg a := by
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | of k φ => exact trAlg_mapAlg_hom Φ hmul hone htr k φ

end CoeffMap

theorem trC_conjEnd {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [FiniteDimensional ℂ V'] (e : V ≃L[ℂ] V') (a : V →L[ℂ] V) : trC (conjEnd e a) = trC a := by
  rw [trC_apply, trC_apply]
  change LinearMap.trace ℂ V' (e.toLinearEquiv.conj a.toLinearMap) = _
  rw [LinearMap.trace_conj']

end CartanDetection
