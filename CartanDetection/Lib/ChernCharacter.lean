module
public import CartanDetection.Lib.Clutching
public import CartanDetection.Lib.Orientation
public import CartanDetection.Lib.RightSlant
public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A rational Chern character from Euler classes, fibre integrals and Newton polynomials.
To extract cᵢ(E) for rank r, twist by one degree-one line from each of r-i copies of the
two-torus. In ∏ⱼ(xⱼ + u₁ + ⋯ + uₘ) the coefficient of u₁⋯uₘ is m! cᵢ, since uⱼ²=0.
Here u is represented by the line clutched by the positive identity circle character. -/
@[expose] public section
noncomputable section
open AlgebraicTopology CategoryTheory
namespace CartanDetection

/-- The positive circuit t ↦ [t] on the period-one circle, with rational coefficients. -/
def circleCircuit : RationalHomology (AddCircle (1 : ℝ)) 1 :=
  rationalizeHomology _ 1 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map
    (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap : ℤ →ₗ[ℤ] ULift.{0} ℤ))).app
      (TopCat.of (AddCircle (1 : ℝ))) (AddCircle.fundamentalClass 1))

namespace Chern
open Clutching

abbrev Surface := T × T

def cycle : RationalHomology Surface 2 :=
  unitCross (A := TopCat.of T) (D := TopCat.of T) rfl circleCircuit circleCircuit

def phase (a b : ℝ) (s : Surface) : ℂ := (s.1.toCircle ^ shift a b s.2 : Circle)

theorem continuousAt_phase {a b : ℝ} {s : Surface} (ha : s.2 ≠ a) (hb : s.2 ≠ b) :
    ContinuousAt (phase a b) s := by
  have hs := (continuousAt_shift ha hb).comp (continuous_snd.continuousAt (x := s))
  apply ContinuousAt.congr_of_eventuallyEq
    (f := fun y : Surface => ((y.1.toCircle ^ shift a b s.2 : Circle) : ℂ))
    ((continuous_subtype_val.comp ((AddCircle.continuous_toCircle.comp continuous_fst).zpow _)).continuousAt)
  rw [ContinuousAt, nhds_discrete ℤ, Filter.tendsto_pure] at hs
  filter_upwards [hs] with y hy
  change shift a b y.2 = shift a b s.2 at hy
  simp only [phase, hy]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {B : Type} [TopologicalSpace B] {ι : Type}

/-- Tensor an arbitrary bundle core with the degree-one line on the auxiliary torus,
using the external product cover. The fibre remains F. -/
def twist (Z : VectorBundleCore ℂ B F ι) : VectorBundleCore ℂ (B × Surface) F (ι × ℝ) where
  baseSet i := {x | x.1 ∈ Z.baseSet i.1 ∧ x.2.2 ≠ (i.2 : T)}
  isOpen_baseSet i := ((Z.isOpen_baseSet _).preimage continuous_fst).inter
    (isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp continuous_snd))
  indexAt x := (Z.indexAt x.1, cutAt x.2.2)
  mem_baseSet_at x := ⟨Z.mem_baseSet_at _, ne_cutAt _⟩
  coordChange i j x := phase i.2 j.2 x.2 • Z.coordChange i.1 j.1 x.1
  coordChange_self i x hx v := by simp [phase, Z.coordChange_self i.1 _ hx.1 v]
  continuousOn_coordChange i j := by
    apply ContinuousOn.smul (f := fun x : B × Surface => phase i.2 j.2 x.2)
      (g := fun x : B × Surface => Z.coordChange i.1 j.1 x.1)
    · intro x hx
      exact ((continuousAt_phase hx.1.2 hx.2.2).comp continuous_snd.continuousAt).continuousWithinAt
    · exact (Z.continuousOn_coordChange i.1 j.1).comp continuous_fst.continuousOn
        (fun _ hx => ⟨hx.1.1, hx.2.1⟩)
  coordChange_comp i j k x hx v := by
    simp only [smul_apply, map_smul, smul_smul,
      Z.coordChange_comp i.1 j.1 k.1 _ ⟨⟨hx.1.1.1,hx.1.2.1⟩,hx.2.1⟩]
    congr 1
    rw [phase, phase, phase, ← Circle.coe_mul, ← zpow_add, add_comm, shift_add]

/-- Rationalize an integral class by postcomposing cochains with ℤ → ℚ. -/
def rationalizeClass (n : ℕ)
    (v : (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) : Cohomology B n :=
  let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
  let inc : Z ⟶ ModuleCat.of ℤ ℚ :=
    ModuleCat.ofHom ((Int.castAddHom ℚ).toIntLinearMap.comp ULift.moduleEquiv.toLinearMap)
  (integralComparison B n).symm (HomologicalComplex.homologyMap
    (((TopCat.toSSet.obj (TopCat.of B)).chainComplex Z).linearYonedaObjMap ℤ inc) n v)

variable [FiniteDimensional ℂ F]

def euler (Z : VectorBundleCore ℂ B F ι) : Cohomology B (2 * Module.finrank ℂ F) := by
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  letI (b : B) : Module ℝ (Z.Fiber b) := inferInstanceAs (Module ℝ F)
  letI (b : B) : IsScalarTower ℝ ℂ (Z.Fiber b) := inferInstanceAs (IsScalarTower ℝ ℂ F)
  generalize h : Module.finrank ℂ F = r
  cases r with
  | zero => exact (cupUnit B) 0
  | succ r =>
    exact rationalizeClass _ (TauCeti.complexEulerClass F Z.Fiber h)

/-- Take the Euler class after m twists, integrating over the m auxiliary surfaces. -/
def extracted (i : ℕ) : (m : ℕ) → {B : Type} → [TopologicalSpace B] → {ι : Type} →
    (Z : VectorBundleCore ℂ B F ι) → Module.finrank ℂ F = i + m → Cohomology B (2*i)
  | 0, B, _, _, Z, h => by simpa only [h, Nat.add_zero] using euler Z
  | m+1, B, _, _, Z, h => rightSlantPiece B Surface 2 (2*i) (2*(i+1)) (by omega) cycle
      (extracted (i+1) m (twist Z) (by omega))
termination_by m => m

def chern (Z : VectorBundleCore ℂ B F ι) (i : ℕ) : Cohomology B (2*i) :=
  if h : i ≤ Module.finrank ℂ F then
    let m := Module.finrank ℂ F - i
    ((Nat.factorial m : ℚ)⁻¹) • extracted i m Z (by dsimp [m]; omega)
  else 0

open MonoidalCategory

/-- The Newton power sum in the Chern roots, formed with the rational cup product.
The last term is (-1)ⁿ(n+1)cₙ₊₁; all the other terms involve smaller power sums. -/
def powerSum (Z : VectorBundleCore ℂ B F ι) : (n : ℕ) → Cohomology B (2*n)
  | 0 => (Module.finrank ℂ F : ℚ) • ((cupUnit B) 0)
  | n+1 => ((-1 : ℚ)^n * (n+1 : ℕ)) • chern Z (n+1) +
      ∑ j : Fin n, ((-1 : ℚ)^j.val) • ((TopCat.of B).singularCup ℚ (λ_ QCoeff).inv
        (λ_ QCoeff).hom (2*(j.val+1)) (2*(n-j.val)) (2*(n+1)) (by omega)
        (chern Z (j.val+1)) (powerSum Z (n-j.val)))
termination_by n => n
decreasing_by omega

/-- Sum chₙ = pₙ/n! through the base dimension. Each summand is genuinely homogeneous
of degree 2n in the direct sum, so there are no odd components. -/
def character (Z : VectorBundleCore ℂ B F ι) (dim : ℕ) :
    {c : Total B // ∀ n, Odd n → c n = 0} := by
  classical
  refine ⟨∑ n ∈ Finset.range (dim/2+1), DirectSum.of _ (2*n)
    ((Nat.factorial n : ℚ)⁻¹ • powerSum Z n), ?_⟩
  intro n hn
  obtain ⟨k, hk⟩ := hn
  rw [DFinsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro j _
  exact DirectSum.of_eq_of_ne _ _ _ (by omega)

end Chern
end CartanDetection
