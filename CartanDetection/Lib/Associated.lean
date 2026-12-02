module
public import Mathlib.Topology.VectorBundle.Basic
public import CartanDetection.Lib.DoubleCover

/-! Associated homogeneous vector bundles and descent from the isotropy double cover. -/
@[expose] public section
noncomputable section
open Manifold
namespace CartanDetection
namespace Presentation
variable {X : SymmetricSpace} (P : Presentation X)

structure LocalSection (x : X.M) where
  U : Set X.M
  isOpen : IsOpen U
  mem : x ∈ U
  s : X.M → P.group.G
  continuous : ContinuousOn s U
  sectionOn : ∀ b ∈ U, P.proj (s b) = b

def localSection (x : X.M) : P.LocalSection x := Classical.choice <| by
  obtain ⟨U, ho, hx, s, hs, hr⟩ :=
    P.projection_submersion.exists_contMDiffOn_section_of_surjective P.onto x
  exact ⟨⟨U, ho, hx, s, hs.continuousOn, hr⟩⟩

abbrev overlap (i j : X.M) := (P.localSection i).U ∩ (P.localSection j).U

def transition (i j x : X.M) : P.isotropy := by
  classical
  exact if h : x ∈ P.overlap i j then
    ⟨((P.localSection j).s x)⁻¹ * (P.localSection i).s x, (P.fiber ..).mp
      (((P.localSection j).sectionOn x h.2).trans ((P.localSection i).sectionOn x h.1).symm)⟩
  else 1

theorem transition_val (i j x : X.M) (h : x ∈ P.overlap i j) :
    (P.transition i j x).val = ((P.localSection j).s x)⁻¹ * (P.localSection i).s x := by
  simp [transition, h]

theorem continuousOn_transition (i j : X.M) : ContinuousOn (P.transition i j) (P.overlap i j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Continuous.subtype_mk
  change Continuous fun x : P.overlap i j => (P.transition i j x.val).val
  simp_rw [P.transition_val i j _ (Subtype.prop _)]
  exact (continuousOn_iff_continuous_domRestrict.mp
    ((P.localSection j).continuous.mono Set.inter_subset_right)).inv.mul
    (continuousOn_iff_continuous_domRestrict.mp
      ((P.localSection i).continuous.mono Set.inter_subset_left))

/-- Bundle associated to a continuous K-representation. Coordinates in section i
are converted to coordinates in section j by acting with sⱼ⁻¹sᵢ. -/
def associatedCore {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : P.isotropy →* (V →L[ℂ] V)) (ha : Continuous a) : VectorBundleCore ℂ X.M V X.M where
  baseSet i := (P.localSection i).U
  isOpen_baseSet i := (P.localSection i).isOpen
  indexAt := id
  mem_baseSet_at x := (P.localSection x).mem
  coordChange i j x := a (P.transition i j x)
  coordChange_self i x hx v := by
    have he : P.transition i i x = 1 := Subtype.ext <| (P.transition_val _ _ _ ⟨hx,hx⟩).trans
      (inv_mul_cancel _)
    rw [he, map_one]; rfl
  continuousOn_coordChange i j := ha.comp_continuousOn (P.continuousOn_transition i j)
  coordChange_comp i j k x hx v := by
    have he : P.transition j k x * P.transition i j x = P.transition i k x := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, P.transition_val _ _ _ ⟨hx.1.2,hx.2⟩,
        P.transition_val _ _ _ hx.1, P.transition_val _ _ _ ⟨hx.1.1,hx.2⟩]
      group
    exact DFunLike.congr_fun ((map_mul a _ _).symm.trans (congrArg a he)) v

end Presentation

namespace CoverData
variable {X : SymmetricSpace} {P : Presentation X} (C : CoverData P)

def toIsotropy : C.H.G →* P.isotropy :=
  C.q.codRestrict _ fun h => (C.image _).mp ⟨h,rfl⟩

theorem ontoIsotropy : Function.Surjective C.toIsotropy := fun k => by
  obtain ⟨h, hh⟩ := (C.image _).mpr k.prop
  exact ⟨h, Subtype.ext hh⟩

theorem z_central (g : C.H.G) : Commute C.z g := by
  have hz := (C.kernel C.z).mpr (.inr rfl)
  have h : C.q (g * C.z * g⁻¹) = 1 := by simp [hz]
  rcases (C.kernel _).mp h with h | h
  · exact (C.nontrivial (by simpa [mul_assoc] using congrArg (fun x => g⁻¹ * x * g) h)).elim
  · exact ((mul_inv_eq_iff_eq_mul.mp h).symm : _)

/-- A continuous monoid action killing the deck involution descends continuously to K. -/
def descend {M : Type} [Monoid M] [TopologicalSpace M]
    (a : C.H.G →* M) (ha : Continuous a) (hz : a C.z = 1) :
    {b : P.isotropy →* M // Continuous b ∧ ∀ h, b (C.toIsotropy h) = a h} := by
  let f : C(C.H.G, P.isotropy) := ⟨C.toIsotropy, C.smooth.continuous.subtype_mk _⟩
  have hf : Topology.IsQuotientMap f := .of_surjective_continuous C.ontoIsotropy f.continuous
  have fac : Function.FactorsThrough a f := by
    intro x y h
    have hxy : C.q x = C.q y := congrArg Subtype.val h
    have hn : C.q (x⁻¹ * y) = 1 := by simp [hxy]
    have he : a (x⁻¹ * y) = 1 := ((C.kernel _).mp hn).elim
      (fun e => (congrArg a e).trans a.map_one) (fun e => (congrArg a e).trans hz)
    calc a x = a x * a (x⁻¹ * y) := by rw [he, mul_one]
         _ = a y := by rw [← map_mul, mul_inv_cancel_left]
  let g := hf.lift ⟨a, ha⟩ fac
  have hg (h : C.H.G) : g (C.toIsotropy h) = a h := DFunLike.congr_fun (hf.lift_comp (⟨a, ha⟩ : C(C.H.G, M)) fac) h
  refine ⟨{ toFun := g, map_one' := ?_, map_mul' := ?_ }, g.continuous, hg⟩
  · simpa using (hg 1).trans a.map_one
  · rintro k l
    obtain ⟨x, rfl⟩ := C.ontoIsotropy k
    obtain ⟨y, rfl⟩ := C.ontoIsotropy l
    rw [← map_mul, hg, hg, hg, map_mul]

end CoverData
end CartanDetection
