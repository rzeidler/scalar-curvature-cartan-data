module
public import CartanDetection.Lib.PolarContraction
public import TauCeti.Topology.Covering.Proper
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! The continuation step of fixed-group connectedness: compactify a single polar cell by its
walls. If the polar map is locally invertible over the regular set, it is a
covering there by compactness, so the regular open interval of a loop has a
single continuous lift through the prescribed sheet. -/
@[expose] public section
noncomputable section
open Set unitInterval
open scoped Topology
namespace CartanDetection.Helgason
variable {A Y : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

abbrev Time := Ioo (0 : ℝ) 1

def timeInclusion : C(Time,I) := ⟨fun t => ⟨t.val,t.prop.1.le,t.prop.2.le⟩,by fun_prop⟩

theorem contract_regular_interior {o : Y} (P : C(A,Y)) (R : C(I × A,Y))
    (h0 : ∀ a, R (0,a) = o) (h1 : ∀ a, R (1,a) = P a)
    (hf : ∀ a, P a = o → ∀ s, R (s,a) = o) (a0 : A) (ha0 : P a0 = o)
    {reg : Set Y} (ho : IsOpen reg) (hl : IsLocalHomeomorphOn P (P ⁻¹' reg))
    (γ : Path o o) (hg : ∀ t : Time, γ (timeInclusion t) ∈ reg)
    (t₀ : Time) (a₁ : A) (ha₁ : P a₁ = γ (timeInclusion t₀)) : γ.Homotopic (Path.refl o) := by
  classical
  have hcover := IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage ho hl
    (fun S _ hS => (hS.isClosed.preimage P.continuous).isCompact)
  let : ContractibleSpace Time := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨t₀.val,t₀.prop⟩
  let : LocallyPathConnectedSpace Time := isOpen_Ioo.locallyPathConnectedSpace
  obtain ⟨l,⟨_,eq⟩,_⟩ := hcover.existsUnique_continuousMap_lifts (γ.toContinuousMap.comp timeInclusion) ha₁ hg
  let S : Set I := Subtype.val ⁻¹' (Ioo (0 : ℝ) 1)
  let b (t : I) := if ht : t ∈ S then l ⟨t.val,ht⟩ else a0
  have he (t : I) (ht : t ∈ S) : b t = l ⟨t.val,ht⟩ := dite_eq_left ht
  have hoS : IsOpen S := isOpen_Ioo.preimage continuous_subtype_val
  apply loop_contract P R h0 h1 hf γ b
  · intro t
    by_cases ht : t ∈ S
    · exact (congrArg P (he t ht)).trans (congrFun eq ⟨t.val,ht⟩)
    · rw [show b t = a0 from dite_eq_right ht,ha0]
      have e : t = 0 ∨ t = 1 := by
        change ¬ (0 < t.val ∧ t.val < 1) at ht
        rcases le_iff_lt_or_eq.mp t.prop.1 with h | h
        · exact Or.inr (Subtype.ext (eq_of_le_of_not_lt t.prop.2 (fun u => ht ⟨h,u⟩)))
        · exact Or.inl (Subtype.ext h.symm)
      rcases e with rfl | rfl <;> simp
  · intro t ht₀ ht₁
    have ht : t ∈ S := ⟨lt_of_le_of_ne t.prop.1 (fun h => ht₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne t.prop.2 (fun h => ht₁ (Subtype.ext h))⟩
    apply ContinuousOn.continuousAt (s := S) _ (hoS.mem_nhds ht)
    apply continuousOn_iff_continuous_domRestrict.mpr
    let i : C(S,Time) := ⟨fun u => ⟨u.val.val,u.prop⟩,by fun_prop⟩
    exact (l.continuous.comp i.continuous).congr fun u => (he u.val u.prop).symm

end CartanDetection.Helgason
