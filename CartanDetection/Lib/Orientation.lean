module
public import CartanDetection.Lib.RationalCohomology
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! Normalize the top cohomology class by evaluation on the integral fundamental class. -/
@[expose] public section
noncomputable section
open CategoryTheory TauCeti
namespace CartanDetection

/-- Compare our ℚ-linear cohomology with the integral-chain model used by
`HomologicalOrientation.evalFundamentalClass`. The two Kronecker isomorphisms forget the
scalar structure on cochains without changing their evaluation on rational homology. -/
def integralComparison (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    Cohomology Y n ≃+ ((TopCat.of Y).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ ℚ) n).carrier := by
  letI : Injective QCoeff := Module.injective_object_of_injective_module
    (inj := Module.injective_of_isSemisimpleRing ℚ ℚ)
  let X := TopCat.of Y
  let e := X.singularKroneckerEquiv (R := QCoeff) (M := QCoeff) ℚ n
  let f := X.singularKroneckerEquiv (R := QCoeff) (M := QCoeff) ℤ n
  let i := TauCeti.singularCohomologyIntegralIso ℚ QCoeff X n
  let liftIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
    LinearEquiv.toModuleIso ULift.moduleEquiv
  let j := X.singularCohomologyChainCoefficientIso ℤ (ModuleCat.of ℤ ℚ) liftIso n
  exact e.toAddEquiv.trans <| f.symm.toAddEquiv.trans <|
    i.toLinearEquiv.toAddEquiv.trans j.toLinearEquiv.toAddEquiv

variable {Y E : Type} [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E Y]

/-- Includes dimension zero; choose once, since a change of orientation changes only the sign. -/
def chosenOrientation (Y E : Type) [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E Y] [SimplyConnectedSpace Y] :
    HomologicalOrientation Y E (Module.finrank ℝ E) :=
  (HomologicalOrientation.nonempty_of_simplyConnectedSpace rfl).some

variable [CompactSpace Y] [ConnectedSpace Y] (o : HomologicalOrientation Y E (Module.finrank ℝ E))

/-- Evaluation equivalence on top-degree rational cohomology, evaluated on `[Y]` with orientation o. -/
def topEvaluation : Cohomology Y (Module.finrank ℝ E) ≃+ ℚ := by
  letI : Injective (ModuleCat.of ℤ ℚ) := (AddCommGrpCat.injective_as_module_iff ℚ).mpr inferInstance
  let ev := o.evalFundamentalClass rfl (ModuleCat.of ℤ ℚ) (ContinuousMap.id Y)
  let e := LinearEquiv.ofBijective ev (o.evalFundamentalClass_id_bijective rfl _)
  exact (integralComparison Y _).trans e.toAddEquiv

def normalizedTopClass : Cohomology Y (Module.finrank ℝ E) := (topEvaluation o).symm 1

@[simp] theorem eval_normalizedTopClass : topEvaluation o (normalizedTopClass o) = 1 :=
  (topEvaluation o).apply_symm_apply 1

theorem normalizedTopClass_ne_zero : normalizedTopClass o ≠ 0 := by
  intro h
  simpa [h] using (eval_normalizedTopClass o)

end CartanDetection
