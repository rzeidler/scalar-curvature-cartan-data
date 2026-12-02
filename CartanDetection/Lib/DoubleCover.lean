module
public import CartanDetection.Lib.Isotropy
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.Covering.Quotient

/-! Smooth compact double covers obtained by pulling back a continuous group homomorphism. -/
@[expose] public section
noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace CartanDetection

/-- A spin isotropy cover, with the map to the ambient group and the nontrivial kernel element. -/
structure CoverData {X : SymmetricSpace} (P : Presentation X) where
  H : CompactLie
  q : H.G →* P.group.G
  smooth : ContMDiff (model H.E) (model P.group.E) ∞ q
  image (g : P.group.G) : (∃ h, q h = g) ↔ P.sigma g = g
  z : H.G
  nontrivial : z ≠ 1
  kernel (h : H.G) : q h = 1 ↔ h = 1 ∨ h = z

namespace CoverData
variable {X : SymmetricSpace} (P : Presentation X)

/-- The actual fibre product of the two group maps. Its projection to K is a
local diffeomorphism for the pulled-back charts. -/
def pullback {S A : Type} [Group S] [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [IsTopologicalGroup S] [Group A] [TopologicalSpace A] [T2Space A]
    (i : P.isotropy →ₜ* A) (p : S →ₜ* A) (onto : Function.Surjective p)
    (z : S) (hz : z ≠ 1) (ker : ∀ s, p s = 1 ↔ s = 1 ∨ s = z) : CoverData P := by
  let K := P.isotropy
  let Γ : Subgroup (K × S) := (i.toMonoidHom.comp (MonoidHom.fst K S)).eqLocus
    (p.toMonoidHom.comp (MonoidHom.snd K S))
  have hΓ : IsClosed (Γ : Set (K × S)) :=
    isClosed_eq (i.continuous.comp continuous_fst) (p.continuous.comp continuous_snd)
  letI : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ.isCompact
  let q := (MonoidHom.fst K S).comp Γ.subtype
  have hsur : Function.Surjective q := fun k => by
    obtain ⟨s, hs⟩ := onto (i k)
    exact ⟨⟨(k,s), hs.symm⟩, rfl⟩
  let zz : Γ := ⟨(1,z), (map_one i).trans ((ker z).mpr (Or.inr rfl)).symm⟩
  have hker (h : Γ) : q h = 1 ↔ h = 1 ∨ h = zz := by
    constructor
    · intro h1
      have hh : i h.val.1 = p h.val.2 := h.prop
      change h.val.1 = 1 at h1
      rw [h1, map_one] at hh
      exact ((ker _).mp hh.symm).imp (fun h2 => Subtype.ext (Prod.ext h1 h2))
        (fun h2 => Subtype.ext (Prod.ext h1 h2))
    · rintro (rfl | rfl) <;> rfl
  have hfin : (q.ker : Set Γ).Finite :=
    ((finite_singleton zz).insert 1).subset fun x hx => (hker x).mp hx
  have hl : IsLocalHomeomorph q :=
    ((Topology.IsQuotientMap.of_surjective_continuous hsur (continuous_fst.comp continuous_subtype_val)
      ).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hfin.isDiscrete).isCoveringMap.isLocalHomeomorph
  let E := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := model P.group.E) K).toSubmodule
  letI : ChartedSpace E K := P.isotropyLieData.chartedSpace
  letI : LieGroup (model E) ∞ K := P.isotropyLieData.lieGroup
  letI : ChartedSpace E Γ := hl.chartedSpaceComap
  letI : LieGroup (model E) ∞ Γ := hl.lieGroup_chartedSpaceComap q.map_mul
  refine { H := { G := Γ, E := E }, q := K.subtype.comp q,
           smooth := P.isotropyLieData.contMDiff_subtypeVal.comp hl.contMDiff_chartedSpaceComap,
           z := zz, nontrivial := fun h => hz (congrArg (fun s : Γ => s.val.2) h),
           image := ?_, kernel := ?_ }
  · intro g
    constructor
    · rintro ⟨x, rfl⟩
      exact (q x).prop
    · intro hg
      obtain ⟨x, hx⟩ := hsur ⟨g, hg⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  · intro h
    exact (show (q h).val = (1 : K).val ↔ q h = 1 from Subtype.val_inj).trans (hker h)

end CoverData
end CartanDetection
