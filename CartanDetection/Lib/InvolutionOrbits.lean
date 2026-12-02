module
public import CartanDetection.Lib.TwistedPullback
public import CartanDetection.Lib.OddChernCalculus

/-! Consequences of the involution pairing `ρ_{τ(i)} ≅ ρ_i ∘ σ` for the odd classes on `X`:
`η_{τ(i)} = -η_i`, and `η_i = 0` at fixed points of `τ`
(the first step of the twisted Weyl product formula). -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module
open scoped Manifold ContDiff
namespace CartanDetection

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [FiniteDimensional ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem oddChernClass_congr {γ γ' γi γi' : EndMap I N V} (h : ∀ x, γ x = γ' x)
    (h₂ : ∀ x, γ x * γi x = 1) (h₁' : ∀ x, γi' x * γ' x = 1) :
    oddChernClass γ γi = oddChernClass γ' γi' := by
  rw [oddChernClass, oddChernClass]
  exact Finset.sum_congr rfl fun k _ => by rw [oddChernForm_congr h h₂ h₁' k]

theorem oddChernClass_constOne :
    oddChernClass (constOne (I := I) (M := N) (V := V)) constOne = 0 := by
  rw [oddChernClass]
  exact Finset.sum_eq_zero fun k _ => by rw [oddChernForm_constOne, closedClass_zero, map_zero]

/-- The odd character pulls back to zero along the constant map to the identity. -/
theorem pullback_one_oddCharacter {H₀ : CompactLie} (ρ : UnitaryRep H₀) :
    pullback (fun _ : N => (1 : H₀.G))
      (contMDiff_const : ContMDiff I (model H₀.E) ∞ fun _ : N => (1 : H₀.G))
      (oddCharacter ρ) = 0 := by
  rw [pullback_oddCharacter, ← oddChernClass_constOne (I := I) (N := N) (V := ρ.V)]
  exact oddChernClass_congr (fun _ => map_one ρ.act)
    (fun _ => by change ρ.act 1 * ρ.act 1⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one])
    (fun _ => one_mul _)

/-- Inversion acts by `-1` on the odd character. -/
theorem pullback_inv_oddCharacter {H₀ : CompactLie} (ρ : UnitaryRep H₀) (u : N → H₀.G)
    (hu : ContMDiff I (model H₀.E) ∞ u) :
    pullback (fun n => (u n)⁻¹) hu.inv (oddCharacter ρ) = -pullback u hu (oddCharacter ρ) := by
  have h := pullback_mul_oddCharacter ρ u (fun n => (u n)⁻¹) hu hu.inv
  have he : (fun n => u n * (u n)⁻¹) = fun _ : N => (1 : H₀.G) := funext fun n => mul_inv_cancel _
  rw [pullback_congr he _ (contMDiff_const : ContMDiff I (model H₀.E) ∞ fun _ : N => (1 : H₀.G)),
    pullback_one_oddCharacter] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem oddChernClass_mapEnd {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [FiniteDimensional ℂ V'] (Φ : (V →L[ℂ] V) →L[ℝ] (V' →L[ℂ] V'))
    (hmul : ∀ a b, Φ a * Φ b = Φ (a * b)) (hone : Φ 1 = 1)
    (htr : ∀ (c : ℂ) a, reTrace c (Φ a) = reTrace c a) (γ γi : EndMap I N V) :
    oddChernClass (mapEnd Φ γ) (mapEnd Φ γi) = oddChernClass γ γi := by
  rw [oddChernClass, oddChernClass]
  exact Finset.sum_congr rfl fun k _ => by rw [oddChernForm_mapEnd Φ hmul hone htr]

/-- Representations intertwined along a smooth map `s` of the group have odd characters related
by pullback along `s`. -/
theorem oddCharacter_of_intertwiner {H₀ : CompactLie} (ρ ρ' : UnitaryRep H₀) (s : H₀.G → H₀.G)
    (hs : ContMDiff (model H₀.E) (model H₀.E) ∞ s) (e : ρ.V ≃L[ℂ] ρ'.V)
    (he : ∀ g v, e (ρ.act (s g) v) = ρ'.act g (e v)) :
    oddCharacter ρ' = pullback s hs (oddCharacter ρ) := by
  have hpt (g : H₀.G) : ρ'.act g = conjEnd e (ρ.act (s g)) := by
    ext x
    rw [conjEnd_apply, he, e.apply_symm_apply]
  have h1 := oddChernClass_congr (I := model H₀.E)
    (γ := ⟨ρ'.act, ρ'.smooth⟩) (γ' := mapEnd (conjEnd e) (repMap ρ s hs))
    (γi := ⟨fun g => ρ'.act g⁻¹, ρ'.smooth.comp (contMDiff_inv _ _)⟩)
    (γi' := mapEnd (conjEnd e) (repMap ρ (fun n => (s n)⁻¹) hs.inv)) hpt
    (fun g => by change ρ'.act g * ρ'.act g⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one])
    (fun g => by
      change conjEnd e (ρ.act (s g)⁻¹) * conjEnd e (ρ.act (s g)) = 1
      rw [conjEnd_mul, ← map_mul, inv_mul_cancel, map_one, conjEnd_one])
  rw [pullback_oddCharacter]
  exact h1.trans (oddChernClass_mapEnd (conjEnd e) (conjEnd_mul e) (conjEnd_one e)
    (reTrace_conjEnd e) _ _)

end General

variable {X : SymmetricSpace} (P : Presentation X)

theorem sigma_cartanMap (x : X.M) : P.sigma ((cartanMap P).val x) = ((cartanMap P).val x)⁻¹ := by
  obtain ⟨g, rfl⟩ := P.onto x
  rw [(cartanMap P).prop, map_mul, map_inv, P.invol g, mul_inv_rev, inv_inv]

end CartanDetection
