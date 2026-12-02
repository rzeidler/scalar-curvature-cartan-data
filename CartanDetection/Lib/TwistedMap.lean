module
public import CartanDetection.Lib.FlagManifold
public import CartanDetection.Lib.TwistedStabilizer

@[expose] public section
noncomputable section
open Manifold
open scoped ContDiff Manifold
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

/-- The twisted Weyl map on cosets. Multiplying a representative on the right by
an element of the torus does not affect the result: it is fixed by σ and commutes with t. -/
def twistedWeylMap : {f : C(Flag P × TK P, P.group.G) // ∀ g : P.group.G, ∀ t : TK P,
    f (g, t) = g * (t : P.group.G) * (P.sigma g)⁻¹} := by
  let F (x : Flag P × TK P) := x.1.out * (x.2 : P.group.G) * (P.sigma x.1.out)⁻¹
  have hF (g : P.group.G) (t : TK P) : F (g, t) = g * (t : P.group.G) * (P.sigma g)⁻¹ := by
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (isotropyTorus P) g
    change (QuotientGroup.mk g : Flag P).out * _ * _ = _
    rw [hs, map_mul, isotropyTorus_fixed P s, mul_inv_rev]
    have e : g * (s : P.group.G) * t = g * (t : P.group.G) * s := by
      rw [mul_assoc, (isotropyTorus_comm P s t).eq, ← mul_assoc]
    rw [e]
    simp [mul_assoc]
  refine ⟨⟨F, ?_⟩, hF⟩
  have hq := (QuotientGroup.isOpenQuotientMap_mk (N := isotropyTorus P)).prodMap
    (IsOpenQuotientMap.id (X := TK P))
  apply hq.continuous_comp_iff.mp
  change Continuous (fun x : P.group.G × TK P => F (x.1, x.2))
  simp_rw [hF]
  exact (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul
    (P.sigmaSmooth.continuous.comp continuous_fst).inv

/-- Smooth descent in the subgroup and quotient charts, not just continuous descent. -/
theorem twistedWeylMap_smooth :
    let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := model P.group.E) (FlagManifold.closedTorus P)
    letI := d.chartedSpace
    ContMDiff ((model (FlagManifold.E P)).prod
      (model (TauCeti.Lie.lieSubalgebraOfSubgroup (I := model P.group.E) (isotropyTorus P)).toSubmodule)) (model P.group.E) ∞ (twistedWeylMap P).val := by
  intro d
  let := d.chartedSpace
  let := d.lieGroup
  have hπ := Subgroup.isSubmersion_quotientMk (I := model P.group.E) (FlagManifold.closedTorus P)
  refine ((hπ.prodMap Manifold.IsSubmersion.id).contMDiff_comp_iff
    (QuotientGroup.mk_surjective.prodMap Function.surjective_id) le_rfl).1 ?_
  have he : (twistedWeylMap P).val ∘ Prod.map QuotientGroup.mk id =
      fun p : P.group.G × TK P => p.1 * (p.2 : P.group.G) * (P.sigma p.1)⁻¹ :=
    funext fun p => (twistedWeylMap P).prop _ _
  rw [he]
  exact (contMDiff_fst.mul (d.contMDiff_subtypeVal.comp contMDiff_snd)).mul
    (P.sigmaSmooth.comp contMDiff_fst).inv

/-- At a square root of a topological generator the flag slice embeds set-theoretically. -/
theorem exists_injective_twistedSlice :
    ∃ t : TK P, Function.Injective (fun a : Flag P => (twistedWeylMap P).val (a,t)) := by
  obtain ⟨t, ht⟩ := exists_square_generator P
  refine ⟨t, ?_⟩
  intro a b
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
  dsimp only
  rw [(twistedWeylMap P).prop, (twistedWeylMap P).prop]
  intro he
  apply QuotientGroup.eq.mpr
  apply (twistedStabilizer_eq P t ht _).mp
  rw [map_mul, map_inv, mul_inv_rev, inv_inv]
  calc
    _ = g⁻¹ * (h * (t : P.group.G) * (P.sigma h)⁻¹) * P.sigma g := by group
    _ = _ := by rw [← he]; group

end CartanDetection
