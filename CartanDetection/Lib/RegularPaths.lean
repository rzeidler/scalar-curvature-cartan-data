module
public import Mathlib.Topology.Connected.LocallyPathConnected
public import CartanDetection.Lib.PolarLifting

/-! Local-to-global path connectedness of the regular locus and paths with
accessible singular endpoints, for the avoidance argument in fixed-group connectedness. -/
@[expose] public section
noncomputable section
open Set
namespace CartanDetection.Helgason

/-- A dense open set in a connected manifold is path connected if deleting its
complement leaves a connected neighbourhood locally at every point. -/
theorem pathConnected_of_local_deletion {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {R : Set Y} (ho : IsOpen R) (hd : Dense R)
    (h : ∀ y, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ IsPreconnected (W ∩ R)) : IsPathConnected R := by
  refine ho.isConnected_iff_isPathConnected.mp ⟨hd.nonempty,?_⟩
  intro A B hA hB cover nA nB
  let C := closure (R ∩ A)
  let D := closure (R ∩ B)
  have hcover : (univ : Set Y) ⊆ C ∪ D := by
    rw [← hd.closure_eq,← closure_union]
    exact closure_mono (fun y hy => (cover hy).elim (fun h => Or.inl ⟨hy,h⟩) (fun h => Or.inr ⟨hy,h⟩))
  obtain ⟨y,_,hc,hd'⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ (α := Y)) C D
    isClosed_closure isClosed_closure hcover (by simpa [C] using nA.closure) (by simpa [D] using nB.closure)
  obtain ⟨W,hW,hy,hw⟩ := h y
  obtain ⟨a,ha,har,hA'⟩ := mem_closure_iff.mp hc W hW hy
  obtain ⟨b,hb,hbr,hB'⟩ := mem_closure_iff.mp hd' W hW hy
  obtain ⟨p,⟨_,hp⟩,hab⟩ := hw A B hA hB (fun _ hx => cover hx.2) ⟨a,⟨ha,har⟩,hA'⟩ ⟨b,⟨hb,hbr⟩,hB'⟩
  exact ⟨p,hp,hab⟩

/-- Join two accessible endpoints through a path-connected open locus, with
only the two original endpoints allowed to be singular. -/
theorem accessible_join {Y : Type*} [TopologicalSpace Y] {R : Set Y} (h : IsPathConnected R)
    {a b c d : Y} (α : Path a c) (lastRay : Path b d)
    (hα : ∀ t : unitInterval, 0 < t.val → α t ∈ R) (hlastRay : ∀ t : unitInterval, 0 < t.val → lastRay t ∈ R) :
    ∃ δ : Path a b, ∀ t : Time, δ (timeInclusion t) ∈ R := by
  obtain ⟨β,hβ⟩ := h.joinedIn c (α.target ▸ hα 1 zero_lt_one) d (lastRay.target ▸ hlastRay 1 zero_lt_one)
  refine ⟨(α.trans β).trans lastRay.symm, fun t => ?_⟩
  have lo := t.prop.1
  have hi := t.prop.2
  rw [Path.trans_apply]; split_ifs with ht
  · rw [Path.trans_apply]; split_ifs with hu
    · apply hα; change 0 < 2*(2*t.val); positivity
    · exact hβ _
  · apply hlastRay
    change 0 < 1-(2*t.val-1)
    linarith

end CartanDetection.Helgason
