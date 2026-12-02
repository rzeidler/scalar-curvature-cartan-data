module
public import CartanDetection.Lib.DoubleCover
public import CartanDetection.Lib.IsotropyAction
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! The pullback of the Clifford spin projection along the isotropy action. -/
@[expose] public section
noncomputable section
open CliffordAlgebra
namespace CartanDetection

/-- For positive rank use Spin of the actual restricted metric on 𝔭. In rank
zero use the geometric convention Spin(0) = {±1} over the trivial SO(0). -/
def spinCover {X : SymmetricSpace} (P : Presentation X) : CoverData P := by
  classical
  by_cases h : Subsingleton P.tangentPart
  · exact CoverData.pullback (A := Unit) P 1 (1 : ℤˣ →ₜ* Unit)
      (fun _ => ⟨1, Subsingleton.elim _ _⟩) (-1) (by decide)
      (fun s => ⟨fun _ => Int.units_eq_one_or s, fun _ => rfl⟩)
  · have : Nontrivial P.tangentPart := not_subsingleton_iff_nontrivial.mp h
    let Q := P.tangentQuadratic
    have hn : Q.Nondegenerate := P.tangentQuadratic_pos.anisotropic.nondegenerate
    letI : CompactSpace (spinGroup Q) := isCompact_iff_compactSpace.mp
      ((isCompact_spinGroup_iff_posDef_or_negDef Q hn).mpr (.inl P.tangentQuadratic_pos))
    let p : spinGroup Q →ₜ* TauCeti.QuadraticMap.specialOrthogonalGroup Q :=
      ⟨spinToSpecialOrthogonal Q, TauCeti.CliffordAlgebra.continuous_spinToSpecialOrthogonal Q⟩
    exact CoverData.pullback P P.isotropySO p
      (spinToSpecialOrthogonal_surjective_of_posDef Q P.tangentQuadratic_pos)
      (spinGroup.negOne Q hn.ne_zero) (spinGroup.negOne_ne_one Q hn.ne_zero)
      (mem_ker_spinToSpecialOrthogonal_iff Q hn)

end CartanDetection
