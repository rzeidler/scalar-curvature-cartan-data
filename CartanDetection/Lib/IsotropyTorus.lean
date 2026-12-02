module
public import CartanDetection.Lib.SubgroupTangent
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import Mathlib.Algebra.Module.Submodule.Union
public import CartanDetection.Lib.Roots

/-! A maximal torus in the fixed group K, viewed in G. Its circle coordinates, tangent
dimension, and a regular element do not require the choice of fundamental representations. -/
@[expose] public section
noncomputable section
open Manifold TauCeti.Lie
open scoped ContDiff Manifold
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

theorem exists_isotropy_maximalTorus : ∃ T : Subgroup P.isotropy, IsMaximalTorus T := by
  let d := P.isotropyLieData
  let E := (lieSubalgebraOfSubgroup (I := model P.group.E) P.isotropy).toSubmodule
  let := d.chartedSpace
  let := d.lieGroup
  exact exists_isMaximalTorus (model E)

def maximalTorusInK : Subgroup P.isotropy := (exists_isotropy_maximalTorus P).choose

theorem maximalTorusInK_maximal : IsMaximalTorus (maximalTorusInK P) :=
  (exists_isotropy_maximalTorus P).choose_spec

def isotropyTorus := (maximalTorusInK P).map P.isotropy.subtype
abbrev TK := ↥(isotropyTorus P)
abbrev Flag := P.group.G ⧸ isotropyTorus P
abbrev torusLie := subgroupLie P.group (isotropyTorus P)

theorem isotropyTorus_fixed (t : TK P) : P.sigma t = t := by
  obtain ⟨k, _, hk⟩ := t.prop
  exact hk ▸ k.prop

theorem isotropyTorus_isTorus : IsTorus (isotropyTorus P) :=
  (maximalTorusInK_maximal P).isTorus.map P.isotropy.subtype continuous_subtype_val

instance : CompactSpace (TK P) := isCompact_iff_compactSpace.mp (isotropyTorus_isTorus P).isCompact

theorem isotropyTorus_comm (s t : TK P) : Commute (s : P.group.G) t := by
  let := (isotropyTorus_isTorus P).isMulCommutative
  exact congrArg Subtype.val (mul_comm' s t)

def isotropyTorusCoordinates : TK P ≃ₜ* (Fin (Module.finrank ℝ (torusLie P)) → Circle) := by
  have hd := finrank_subgroupLie P.group (isotropyTorus P)
    (EmbeddedLieSubgroupData.ofIsClosed (I := model P.group.E) (isotropyTorus_isTorus P).isCompact.isClosed)
  rw [hd]
  exact ((isotropyTorus_isTorus P).nonempty_continuousMulEquiv_pi_circle (I := model P.group.E)).some

theorem exists_chamberPoint :
    ∃ u : torusLie P, ∀ α ∈ adjointRoots P.group (isotropyTorus P) ⊤, α u ≠ 0 := by
  let S := adjointRoots P.group (isotropyTorus P) ⊤
  let : Finite S := (adjointRoots_finite ..).to_subtype
  obtain ⟨u, hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun a : S => a.val) fun a => by
      by_contra! h
      exact a.prop.1 (LinearMap.ext h)
  exact ⟨u, fun α hα => hu ⟨α,hα⟩⟩

def chamberPoint := (exists_chamberPoint P).choose

theorem chamberRegular (α) (h : α ∈ adjointRoots P.group (isotropyTorus P) ⊤) :
    α (chamberPoint P) ≠ 0 := (exists_chamberPoint P).choose_spec _ h

end CartanDetection
