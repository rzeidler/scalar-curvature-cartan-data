module
public import CartanDetection.Lib.ConstructionDef
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.Perm.Sign

/-! The restricted-character Jacobian on G/T. We evaluate its entries directly on
the flag rather than choosing weight bases of all the fundamental representations. -/
@[expose] public section
noncomputable section
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

namespace Jacobian

abbrev rows := representativeIndices (construction P).orbitComplement
abbrev Idx := Fin (rows P).length

/-- The integral cocharacter in column i, with period one. -/
def column (j : Fin (Module.finrank ℝ (torusLie P))) : C(Clutching.T, TK P) :=
  ⟨fun t => (isotropyTorusCoordinates P).symm (Pi.mulSingle j t.toCircle),
    (isotropyTorusCoordinates P).symm.continuous.comp
      ((continuous_mulSingle j).comp AddCircle.continuous_toCircle)⟩

/-- The ordinary conjugation family [g],t ↦ g bᵢ(t) g⁻¹. This is not the
σ-twisted Weyl map: at time zero it is the identity everywhere on G/T. -/
def gauge (i : Fin (Module.finrank ℝ (torusLie P))) : C(Flag P × Clutching.T, P.group.G) := by
  let u := column P i
  let F (x : Flag P × Clutching.T) := x.1.out * (u x.2 : P.group.G) * x.1.out⁻¹
  have he (g : P.group.G) (t : Clutching.T) : F (g,t) = g * (u t : P.group.G) * g⁻¹ := by
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (isotropyTorus P) g
    change (QuotientGroup.mk g : Flag P).out * _ * _ = _
    rw [hs, mul_inv_rev, mul_assoc g, (isotropyTorus_comm P s (u t)).eq, ← mul_assoc]
    group
  refine ⟨F, ?_⟩
  have hq := (QuotientGroup.isOpenQuotientMap_mk (N := isotropyTorus P)).prodMap
    (IsOpenQuotientMap.id (X := Clutching.T))
  apply hq.continuous_comp_iff.mp
  change Continuous (fun x : P.group.G × Clutching.T => F (x.1,x.2))
  simp_rw [he]
  exact (continuous_fst.mul (continuous_subtype_val.comp (u.continuous.comp continuous_snd))).mul
    continuous_fst.inv

/-- Evaluate ∂_{bᵢ}χₐ by circle transgression. On the weight-μ bundle
associated to the torus eigenspace the gauge is scalar of winding μ(bᵢ);
clutching tensors that bundle by the winding-μ(bᵢ) line on the two circles.
Slanting first over clutching time and then over bᵢ therefore gives
μ(bᵢ) ch(Eμ), with multiplicity already included in Eμ. -/
def entry (a i : Idx P) : Total (Flag P) :=
  rightSlant (Flag P) Clutching.T 1 circleCircuit
    (Rational.pullback (gauge P (i.cast (construction P).orbitRank)) (Rational.oddCharacter ((construction P).reps.get ((rows P).get a))))

end Jacobian

/-- Leibniz expansion of det(∂_{bᵢ}χₐ) evaluated in rational cohomology.
The empty permutation contributes the cup unit in rank zero. -/
def jacobianCharacter : Total (Flag P) := by
  classical
  exact ∑ σ : Equiv.Perm (Jacobian.Idx P), (Equiv.Perm.sign σ : ℤ) •
    orderedProduct (List.ofFn (fun a => Jacobian.entry P a (σ a)))

end CartanDetection
