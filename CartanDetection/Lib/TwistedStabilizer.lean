module
public import CartanDetection.Lib.IsotropyTorus
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Lie.Subgroup.Torus.Centralizer

/-! A point of the maximal isotropy torus with minimal twisted stabilizer.
Choose t such that t² generates a dense subgroup. An element fixing t by twisted
conjugation centralizes t², hence all of T; it is then fixed by σ and lies in T. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie
open scoped ContDiff Manifold
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

theorem exists_square_generator : ∃ t : TK P, closedZpowers ((t : P.group.G)^2) = isotropyTorus P := by
  obtain ⟨u, hu, he⟩ := (isotropyTorus_isTorus P).exists_closedZpowers_eq (I := model P.group.E)
  let e := isotropyTorusCoordinates P
  choose y hy using fun i => Circle.exists_pow_nat_eq (e ⟨u, hu⟩ i) (n := 2) (by decide)
  have hh : e.symm y ^ 2 = ⟨u, hu⟩ := e.injective (by rw [map_pow, e.apply_symm_apply]; exact funext hy)
  exact ⟨e.symm y, (congrArg closedZpowers (congrArg Subtype.val hh)).trans he⟩

theorem maximalTorusInK_centralizer :
    Subgroup.centralizer (maximalTorusInK P : Set P.isotropy) = maximalTorusInK P := by
  let d := P.isotropyLieData
  let E := (lieSubalgebraOfSubgroup (I := model P.group.E) P.isotropy).toSubmodule
  let := d.chartedSpace
  let := d.lieGroup
  exact (maximalTorusInK_maximal P).centralizer_eq (model E)

theorem twistedStabilizer_eq (t : TK P) (gen : closedZpowers ((t : P.group.G)^2) = isotropyTorus P)
    (g : P.group.G) : g * t * (P.sigma g)⁻¹ = t ↔ g ∈ isotropyTorus P := by
  constructor
  · intro hg
    have e := (mul_inv_eq_iff_eq_mul).mp hg
    have e' := congrArg P.sigma e
    simp only [map_mul, isotropyTorus_fixed, P.invol g] at e'
    have sq : Commute ((t : P.group.G)^2) g := by
      change _ * g = g * _
      rw [sq, mul_assoc, ← e', ← mul_assoc, ← e, mul_assoc]
    have hT : isotropyTorus P ≤ Subgroup.centralizer {g} := by
      rw [← gen, closedZpowers_le (Set.isClosed_centralizer _)]
      exact Subgroup.mem_centralizer_singleton_iff.mpr sq
    have ht := (Subgroup.mem_centralizer_singleton_iff.mp (hT t.prop)).eq
    have hK : P.sigma g = g := mul_left_cancel (e.symm.trans ht.symm)
    let k : P.isotropy := ⟨g, hK⟩
    refine ⟨k, ?_, rfl⟩
    rw [← maximalTorusInK_centralizer]
    intro a ha
    exact Subtype.ext ((Subgroup.mem_centralizer_singleton_iff.mp (hT ⟨a, ha, rfl⟩)).eq)
  · intro hg
    let a : TK P := ⟨g,hg⟩
    rw [show P.sigma g = g from isotropyTorus_fixed P a,
      show g * t = t.val * g from (isotropyTorus_comm P a t).eq, mul_inv_cancel_right]

end CartanDetection
