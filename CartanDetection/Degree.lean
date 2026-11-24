module
public import CartanDetection.Construction
public import CartanDetection.RightSlant
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Topology.Algebra.Group.Quotient

/-! Conditional Proposition 3.12. The torus integral and its degree shift are implemented;
the degree, odd-character, and flag Euler identities are remaining geometric proof targets. -/
@[expose] public section
noncomputable section
open DirectSum
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

abbrev Flag := P.group.G ⧸ (construction P).TK
abbrev flagDim := P.group.dim - Module.finrank ℝ (torusLie P)

def topPart : Submodule ℚ (Total (Flag P)) :=
  LinearMap.range (DirectSum.lof ℚ ℕ (Cohomology (Flag P)) (flagDim P))

abbrev TK := ↥(construction P).TK

/-- The twisted Weyl map on cosets (continuity and descent are pending). -/
def twistedWeylMap : {f : C(Flag P × TK P, P.group.G) // ∀ g : P.group.G, ∀ t : TK P,
    f (g, t) = g * (t : P.group.G) * (P.sigma g)⁻¹} := by sorry

/-- The rational image of the integral class for the chosen orientation of T_K. -/
def torusFundamentalClass : RationalHomology (TK P) (Module.finrank ℝ (torusLie P)) := by
  letI := (construction P).torusCompact
  letI := (construction P).torusCharts
  exact rationalizeHomology _ _ ((construction P).torusOrientation.fundamentalClass rfl)

def torusSlant := rightSlant (Flag P) (TK P) _ (torusFundamentalClass P)

def torusIntegral := (torusSlant P).comp (pullback (twistedWeylMap P).val)
/-- Integration along π : G/T_K → X. -/
def flagIntegral : Total (Flag P) →ₗ[ℚ] Total X.M := by sorry
def flagProjection : {f : C(Flag P, X.M) // ∀ g : P.group.G, f g = P.proj g} := by sorry

/-- Torus character of the restricted fundamental-character Jacobian. -/
def jacobianCharacter : Total (Flag P) := by sorry

def flagClass := cup (jacobianCharacter P)
  (pullback (flagProjection P).val (oddProduct (construction P).datum))

/-- Dimension shift after integration over T_K. -/
theorem torus_orientation_pure : torusIntegral P (groupOrientation P.group) ∈ topPart P := by
  simp only [torusIntegral, LinearMap.comp_apply, groupOrientation, pullback, DirectSum.lmap_of]
  exact rightSlant_pure _ _ _ _ _ _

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
