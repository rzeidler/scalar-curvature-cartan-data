module
public import CartanDetection.Lib.PointJacobian
public import CartanDetection.Lib.DegreeAssembly
public import CartanDetection.Lib.EulerConstant

/-! A Cartan datum for the trivial presentation of the point by a compact simply connected group
`H`, built from a fundamental datum on the ambient torus: no odd factors, `W⁰` the module of the
cover with character `weylNum ρ_K / weylElt` and `W¹ = 0`. The character identity is the
statement that the Jacobian of the fundamental characters is a multiple of the Weyl denominator.
-/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection
namespace PointConstruction

variable (H : CompactLie) [SimplyConnectedSpace H.G]

local notation "P₀" => pointPresentation H
local notation "IF" => model (FlagManifold.E (pointPresentation H))
local notation "IX" => model pointSpace.E
local notation "RF" => FormAlg IF (Flag (pointPresentation H)) ℂ
local notation "dF" => finrank ℝ (FlagManifold.E (pointPresentation H))

attribute [local instance] centerAlgebra
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

open ExpAlgebra ConstructionAssembly

/-- With no odd factors every index is an orbit representative. -/
theorem representativeIndices_empty {n : ℕ} (c : Fin 0 ↪ Fin n) :
    representativeIndices c = List.finRange n := by
  unfold representativeIndices
  rw [List.filter_eq_self]
  intro i _
  simp

theorem get_val_of_eq {n : ℕ} {L : List (Fin n)} (hL : L = List.finRange n) (a : Fin L.length) :
    ((L.get a : Fin n) : ℕ) = a := by
  subst hL
  simp

variable {H} in
/-- The Jacobian of the fundamental characters, reindexed. -/
theorem exists_det_jac_reindex
    (d : FundamentalData (pointPresentation H).group (ambientTorus (pointPresentation H))
      (ambientChamberPoint (pointPresentation H)))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin d.rank)
    (b : Basis ι ℝ (torusLie (pointPresentation H))) :
    ∃ c : ℂ, c ≠ 0 ∧ (jac b (fun a => fch (pointPresentation H) (d.rep (e a)))).det =
      c • weylElt (pointPresentation H) := by
  obtain ⟨c, hc, h⟩ := PointJacobian.exists_det_jac_eq H d (b.reindex e)
  refine ⟨c, hc, ?_⟩
  rw [← h, ← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext a l
  simp [jac, Basis.reindex_apply]

/-- **The Cartan datum of the point.** -/
theorem exists_pointConstruction
    (d : FundamentalData (pointPresentation H).group (ambientTorus (pointPresentation H))
      (ambientChamberPoint (pointPresentation H))) :
    ∃ C : Construction (pointPresentation H), C.reps = List.ofFn d.rep ∧ C.datum.count = 0 ∧
      finrank ℂ C.datum.even.V ≠ finrank ℂ C.datum.odd.V := by
  classical
  -- the module of the cover with character `weylNum ρ_K / weylElt`
  have hper : ∀ u : torusLie P₀, mulInvariantExp (I := model (pointPresentation H).group.E)
      (G := (pointPresentation H).group.G) (u : (pointPresentation H).group.E) = 1 →
      ∃ m : ℤ, rhoK P₀ u = 2 * Real.pi * m := by
    intro u hu
    have hm : ∀ a, ∃ m : ℤ, (d.weight a ∘ₗ Submodule.inclusion (torusLie_le_ambient P₀)) u =
        2 * Real.pi * m := by
      intro a
      obtain ⟨i, hi⟩ := PointJacobian.exists_repBasisWeights_eq H d a
      rw [← hi]
      exact weight_period_int (d.rep a) ((repBasis P₀ (d.rep a)).ne_zero i)
        ((repBasisWeights_spec P₀ (d.rep a)).1 i) u hu
    choose m hm using hm
    refine ⟨∑ a, m a, ?_⟩
    rw [PointJacobian.rhoK_eq_sum H d, LinearMap.sum_apply]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => hm a
  obtain ⟨ρ, ch, hz, hW, hχ, -⟩ := exists_cover_rep (rhoK P₀) rhoK_mem_openChamberK
    (fun _ => ⟨0, by simp⟩) hper
  have hWe : weylElt P₀ * ch = weylElt P₀ := by rw [hW, ← weylElt_eq_weylNum_rhoK]
  -- the Jacobian
  let c0 : Fin 0 ↪ Fin (List.ofFn d.rep).length := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
  have hL : representativeIndices c0 = List.finRange _ := representativeIndices_empty c0
  have hlen : (representativeIndices c0).length = d.rank := by
    rw [hL, List.length_finRange, List.length_ofFn]
  have hrank : (representativeIndices c0).length = finrank ℝ (torusLie P₀) :=
    hlen.trans (PointJacobian.rank_eq H d)
  let b : Basis (Fin (representativeIndices c0).length) ℝ (torusLie P₀) :=
    (Module.finBasis ℝ (torusLie P₀)).reindex (finCongr hrank).symm
  obtain ⟨κ, hκ, hJ⟩ := exists_det_jac_reindex d (finCongr hlen) b
  have hrow : ∀ a : Fin (representativeIndices c0).length,
      (List.ofFn d.rep).get ((representativeIndices c0).get a) = d.rep (finCongr hlen a) := by
    intro a
    rw [List.get_ofFn]
    congr 1
    ext
    exact get_val_of_eq hL a
  refine ⟨{
    reps := List.ofFn d.rep
    fundamental := d.isOrderedFundamental_presentation P₀
    datum :=
      { even := ρ
        odd := zeroRep _
        evenSign := hz
        oddSign := zeroRep_act _
        count := 0
        V := Fin.elim0
        nonzero := fun j => Fin.elim0 j }
    orbitComplement := c0
    factors := fun j => Fin.elim0 j
    orbitRank := hrank
    swap := Equiv.refl _
    swap_involutive := fun _ => rfl
    swap_equiv := fun i => ⟨ContinuousLinearEquiv.refl ℂ _, fun g v => rfl⟩
    mem_complement := fun i => by simp
    character_identity := ?_ }, rfl, rfl, ?_⟩
  · refine ⟨κ⁻¹, inv_ne_zero hκ, fun w hw => ?_⟩
    set u : torusLie P₀ := ⟨coverD P₀ w, hw⟩
    have hR : (Matrix.of fun (a l : Fin (representativeIndices c0).length) =>
        characterDerivative ((List.ofFn d.rep).get ((representativeIndices c0).get a))
          (Module.finBasis ℝ (torusLie P₀) (l.cast hrank) : (pointPresentation H).group.E)
          (coverD P₀ w)).det =
        expEval (jac b (fun a => fch P₀ (d.rep (finCongr hlen a)))).det u := by
      rw [← evalHom_apply P₀ u, RingHom.map_det]
      congr 1
      refine Matrix.ext fun a l => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, evalHom_apply, jac, Matrix.of_apply,
        Matrix.of_apply, expEval_dirDeriv_fch, hrow a]
      simp only [b, Basis.reindex_apply]
      rfl
    have hE : expEval (weylElt P₀) u * expEval ch u = expEval (weylElt P₀) u := by
      rw [← Pi.mul_apply, ← map_mul, hWe]
    change weylDenominator P₀ u * (lieCharacter ρ w - lieCharacter (zeroRep _) w) = _
    rw [hR, hJ, lieCharacter_zeroRep, sub_zero, hχ w hw, ← expEval_weylElt, hE, map_smul,
      Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  · change finrank ℂ ρ.V ≠ finrank ℂ (zeroRep (spinCover P₀).H).V
    rw [Module.finrank_zero_of_subsingleton (M := (zeroRep (spinCover P₀).H).V)]
    intro hρ
    have : Subsingleton ρ.V := Module.finrank_zero_iff.mp hρ
    have hch : ch = 0 := by
      apply expEval_injective
      funext u
      have hu := coverD_coverInverse P₀ (u : (pointPresentation H).group.E) u.2
      have hw : coverD P₀ (coverInverse P₀ (u : (pointPresentation H).group.E)) ∈ torusLie P₀ :=
        hu.symm ▸ u.2
      have hu' : (⟨_, hw⟩ : torusLie P₀) = u := Subtype.ext hu
      have h1 := hχ _ hw
      rw [hu'] at h1
      rw [map_zero, Pi.zero_apply, ← h1]
      unfold lieCharacter
      rw [Subsingleton.elim (ρ.act _).toLinearMap 0, map_zero]
    have h1 := coeff_weylElt_rhoK (P := P₀)
    rw [← hWe, hch, mul_zero] at h1
    simp at h1

end PointConstruction
end CartanDetection