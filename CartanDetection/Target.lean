module
public import CartanDetection.CharacterClasses
public import CartanDetection.OddChernClosed
public import CartanDetection.CharacterInvariance
public import CartanDetection.OddChernCalculus
public import CartanDetection.TwistedPullback
public import CartanDetection.InvolutionOrbits
public import CartanDetection.ChernWeil
public import CartanDetection.Transgression
public import CartanDetection.TransgressionGauge
public import CartanDetection.TransgressionOdd
public import CartanDetection.ProjectionTransgression
public import CartanDetection.FlagDescent
public import CartanDetection.FormAlgebraExtras
public import CartanDetection.LeftInvariantLog
public import CartanDetection.TorusProjection
public import CartanDetection.FlagConnection
public import CartanDetection.WeightTransgression
public import CartanDetection.WeightInvariance
public import CartanDetection.JointWeights
public import CartanDetection.DiagonalForms
public import CartanDetection.WeightDecomposition
public import CartanDetection.AnticommProducts
public import CartanDetection.OddClasses
public import CartanDetection.TwistedWeylDegree
public import CartanDetection.OrbitProduct
public import CartanDetection.PullbackMul
public import CartanDetection.ConjClassForms
public import CartanDetection.ScalarTrace
public import CartanDetection.ShiftDecomposition
public import CartanDetection.RealClasses
public import CartanDetection.DetProduct
public import CartanDetection.ProductFormula
public import CartanDetection.JacobianDescent
public import CartanDetection.FlagWeights
public import CartanDetection.TorusFactor
public import CartanDetection.ExpAlgebra
public import CartanDetection.CharacterExp
public import CartanDetection.ChernHom
public import CartanDetection.CharacterForms
public import CartanDetection.MaurerCartan
public import CartanDetection.WeightCurvDescent
public import CartanDetection.GramPermanent
public import CartanDetection.AlgebraicTransgression
public import CartanDetection.TopIntegral
public import CartanDetection.ChernHomGen
public import CartanDetection.FlagChern
public import CartanDetection.FlagIdentity
public import CartanDetection.ConstructionLemmasA
public import CartanDetection.CoverConnections
public import CartanDetection.EquivariantBasic
public import CartanDetection.OddCharacterInvariant
public import CartanDetection.InvariantDuality
public import CartanDetection.InvariantClasses
public import CartanDetection.AssemblyTools
public import CartanDetection.CoverCharacterFlag
public import CartanDetection.ProductIntegral
public import CartanDetection.PermProduct
public import CartanDetection.EulerLie
public import CartanDetection.DegreeAssembly
public import CartanDetection.EulerConstant
public import CartanDetection.ConstructionLemmasB
public import CartanDetection.AmbientTorus
public import CartanDetection.WeylInvariance
public import CartanDetection.CoverPeriods
public import CartanDetection.FundamentalList
public import CartanDetection.InvolutionData
public import CartanDetection.ScalarConstructed
public import CartanDetection.ConstructionFacts

/-! Conditional Theorem 3.1. Degree detection and the orientation input are stated in real
de Rham cohomology. -/
@[expose] public section
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

/-- Proposition 3.12: the orientation identity on the presentation group
for the fundamental representations of the construction gives degree detection. -/
theorem degreeDetecting_of_orientation
    (h : FundamentalOrientationIdentity (construction P).reps) :
    DegreeDetecting (construction P).datum :=
  (exists_orientationFlag P).elim fun oF =>
    degreeDetecting_of_euler P (construction P) oF (fun oX => exists_euler_const P oF oX) h

/-- Conditional Theorem 3.1: one compatible presentation and one datum detecting both degree
and scalar curvature. The orientation input is a theorem argument, not a global axiom. -/
theorem exists_detecting_cartan_datum (h : OrientationInput) (X : SymmetricSpace) :
    ∃ (P : Presentation X) (D : CartanDatum P), DegreeDetecting D ∧ ScalarDetecting D := by
  obtain ⟨P⟩ := presentation_exists X
  exact ⟨P, (construction P).datum,
    degreeDetecting_of_orientation P (h P.group (construction P).reps (construction P).fundamental),
    constructed_scalarDetecting P⟩

end CartanDetection
