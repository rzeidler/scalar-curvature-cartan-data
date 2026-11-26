module
public import CartanDetection.FlagManifold
public import CartanDetection.TorusCircuit
public import CartanDetection.WeylValue
public import CartanDetection.CharacterJacobian
public import CartanDetection.Gysin
public import CartanDetection.RightSlant
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Topology.Algebra.Group.Quotient

/-! Conditional Proposition 3.12. The torus integral and its degree shift are implemented;
the degree, odd-character, and flag Euler identities are remaining geometric proof targets. -/
@[expose] public section
noncomputable section
open DirectSum Manifold
open scoped ContDiff Manifold
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

abbrev flagDim := P.group.dim - Module.finrank ℝ (torusLie P)

def topPart : Submodule ℚ (Total (Flag P)) :=
  LinearMap.range (DirectSum.lof ℚ ℕ (Cohomology (Flag P)) (flagDim P))

def torusSlant := rightSlant (Flag P) (TK P) _ (torusFundamentalClass P)

def torusIntegral := (torusSlant P).comp (pullback (twistedWeylMap P).val)
def flagProjection : {f : C(Flag P, X.M) // ∀ g : P.group.G, f g = P.proj g} := by
  let q : C(P.group.G, Flag P) := ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
  have hq : Topology.IsQuotientMap q := QuotientGroup.isQuotientMap_mk _
  let π : C(P.group.G, X.M) := ⟨P.proj, P.projSmooth.continuous⟩
  have hf : Function.FactorsThrough π q := by
    intro g h e
    exact (P.fiber g h).mpr (isotropyTorus_fixed P ⟨_, QuotientGroup.eq.mp e⟩)
  exact ⟨hq.lift π hf, fun g => DFunLike.congr_fun (hq.lift_comp π hf) g⟩

/-- Integration along π : G/T_K → X by the graph Thom class and slant against [G/T_K]. -/
def flagIntegral : Total (Flag P) →ₗ[ℚ] Total X.M :=
  Gysin.integral (flagProjection P).val (FlagManifold.fundamentalClass P)

def flagClass := cup (jacobianCharacter P)
  (pullback (flagProjection P).val (oddProduct (construction P).datum))

/-- Dimension shift after integration over T_K. -/
theorem torus_orientation_pure : torusIntegral P (groupOrientation P.group) ∈ topPart P := by
  simp only [torusIntegral, LinearMap.comp_apply, groupOrientation, pullback, DirectSum.lmap_of]
  exact rightSlant_pure _ _ _ _ _ _

/-- The Gysin map takes homogeneous top classes on the flag to multiples of [X]*.
This degree argument does not establish integrality or nonvanishing of the coefficient. -/
theorem flagIntegral_top {a : Total (Flag P)} (ha : a ∈ topPart P) :
    ∃ c : ℚ, flagIntegral P a = c • spaceOrientation X := by
  obtain ⟨v, rfl⟩ := ha
  have hd := quotient_finrank_add P.group (isotropyTorus P) (FlagManifold.closedTorus P)
  change Module.finrank ℝ (FlagManifold.E P) + Module.finrank ℝ (torusLie P) = P.group.dim at hd
  have h := Gysin.integral_pure (flagProjection P).val (FlagManifold.fundamentalClass P) (flagDim P) v
  have he : flagDim P + X.dim - Module.finrank ℝ (FlagManifold.E P) = X.dim := by
    unfold flagDim
    omega
  rw [he] at h
  obtain ⟨u, hu⟩ := h
  let o := chosenOrientation X.M X.E
  refine ⟨topEvaluation o u, hu.symm.trans ?_⟩
  change _ = _ • DirectSum.lof ℚ ℕ _ X.dim (normalizedTopClass o)
  rw [← map_smul]
  apply congrArg
  apply (topEvaluation o).injective
  rw [map_rat_smul, eval_normalizedTopClass, smul_eq_mul, mul_one]

/-- Lemma 3.13 and successive fibre integrations on the orientation class. -/
theorem twistedWeyl_degree : ∃ d : ℤ, d ≠ 0 ∧
    flagIntegral P (torusIntegral P (groupOrientation P.group)) = (d : ℚ) • spaceOrientation X := by
  sorry

/-- Lemma 3.14; retain only the nonvanishing of the signed factor ±2^q. -/
theorem torus_odd_integral : ∃ b : ℚ, b ≠ 0 ∧
    torusIntegral P (orderedProduct ((construction P).reps.map oddCharacter)) = b • flagClass P := by
  sorry

/-- Flag Euler transfer, with nonzero Weyl group order as coefficient. -/
theorem flag_euler_transfer (h : flagClass P ∈ topPart P) : ∃ w : ℕ, w ≠ 0 ∧
    flagIntegral P (flagClass P) = (w : ℚ) • detectionClass (construction P).datum := by sorry

/-- Proposition 3.12, using only the orientation input for the chosen presentation. -/
theorem degreeDetecting_of_orientation
    (h : FundamentalOrientationIdentity (construction P).reps) :
    DegreeDetecting (construction P).datum := by
  obtain ⟨c, hc, eqc⟩ := h
  obtain ⟨b, hb, eqb⟩ := torus_odd_integral P
  have hcb := mul_ne_zero hc hb
  have hT : torusIntegral P (groupOrientation P.group) = (c*b) • flagClass P := by
    rw [eqc, map_smul, eqb, smul_smul]
  have pure := torus_orientation_pure P
  rw [hT] at pure
  have pureL := (topPart P).smul_mem (c*b)⁻¹ pure
  simp only [smul_smul, inv_mul_cancel₀ hcb, one_smul] at pureL
  obtain ⟨w, hw, eqw⟩ := flag_euler_transfer P pureL
  obtain ⟨d, hd, eqd⟩ := twistedWeyl_degree P
  rw [hT, map_smul, eqw, smul_smul] at eqd
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have he := congrArg (fun v : Total X.M => ((c*b)*(w : ℚ))⁻¹ • v) eqd
  simp only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hcb hw'), one_smul] at he
  exact ⟨_, mul_ne_zero (inv_ne_zero (mul_ne_zero hcb hw')) hd', he⟩

end CartanDetection
