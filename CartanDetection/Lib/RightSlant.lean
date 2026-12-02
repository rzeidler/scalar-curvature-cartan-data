module
public import CartanDetection.Lib.RationalCohomology
public import TauCeti.AlgebraicTopology.Cohomology.Slant
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-! Right slant on total rational cohomology in the base-first convention. -/
@[expose] public section
noncomputable section
open AlgebraicTopology CategoryTheory MonoidalCategory
open scoped TensorProduct
namespace CartanDetection

abbrev RationalHomology (Y : Type) [TopologicalSpace Y] (p : ℕ) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℚ) p).obj QCoeff).obj (TopCat.of Y)).carrier

/-- Map integral homology to rational homology by 1 ↦ 1 on chain coefficients, then undo
restriction of scalars. In particular this maps an integral fundamental class to `[Y]_ℚ`. -/
def rationalizeHomology (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of Y)).carrier → RationalHomology Y n := by
  let F := ModuleCat.restrictScalars (algebraMap ℤ ℚ)
  let inc : ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ F.obj QCoeff := ModuleCat.ofHom
    ((Int.castAddHom ℚ).toIntLinearMap.comp ULift.moduleEquiv.toLinearMap)
  exact fun z => (Functor.singularHomologyFunctorObjCompIso F QCoeff n).inv.app (TopCat.of Y)
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map inc).app (TopCat.of Y) z)

variable (B T : Type) [TopologicalSpace B] [TopologicalSpace T]

/-- In bidegrees (base q, fibre p), swapping a fibre-first cross product contributes
(-1)^(p*q). Cancel this to evaluate against `base × fibre`, without a sign. -/
def rightSlantPiece (p q n : ℕ) (h : p + q = n) (z : RationalHomology T p) :
    Cohomology (B × T) n →ₗ[ℚ] Cohomology B q :=
  ((-1 : ℤ) ^ (p*q)) • ((TopCat.singularSlant ℚ QCoeff (TopCat.of T) (TopCat.of B)
    (λ_ QCoeff).hom p q n h z).comp
      (TopCat.singularCohomologyMap (R := QCoeff) (M := QCoeff) (k := ℚ)
        (β_ (TopCat.of T) (TopCat.of B)).hom n).hom)

abbrev unitCross {A D : TopCat.{0}} {i j n : ℕ} (h : i + j = n)
    (x : RationalHomology A i) (y : RationalHomology D j) : RationalHomology (A ⊗ D : TopCat) n :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).map (λ_ QCoeff).hom).app _
    (TopCat.singularHomologyCross A D QCoeff QCoeff i j n h (x ⊗ₜ y))

/-- The sign check: ⟨φ / z, a⟩ = ⟨φ, a × z⟩ with the base class first. -/
theorem eval_rightSlantPiece (p q n : ℕ) (h : p + q = n) (z : RationalHomology T p)
    (φ : Cohomology (B × T) n) (a : RationalHomology B q) :
    (TopCat.of B).singularKronecker ℚ q (rightSlantPiece B T p q n h z φ) a =
      (TopCat.of (B × T)).singularKronecker ℚ n φ
        (unitCross (A := TopCat.of B) (D := TopCat.of T) (n := n) (by omega) a z) := by
  let swap := (β_ (TopCat.of T) (TopCat.of B)).hom
  have hs := ConcreteCategory.congr_hom
    (TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding (C := ModuleCat.{0} ℚ)
      (TopCat.of T) (TopCat.of B) p q n h) (z ⊗ₜ a)
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply] at hs
  let φBT : (TopCat.of B ⊗ TopCat.of T).singularCohomology QCoeff ℚ QCoeff n := φ
  let u := TopCat.singularCohomologyMap (R := QCoeff) (k := ℚ) (M := QCoeff) swap n φBT
  let v := TopCat.singularSlant ℚ QCoeff (TopCat.of T) (TopCat.of B) (λ_ QCoeff).hom p q n h z u
  change (TopCat.singularKronecker (TopCat.of B) ℚ q (((-1 : ℤ) ^ (p*q)) • v)) a = _
  rw [map_zsmul]
  change ((-1 : ℤ) ^ (p*q)) • (TopCat.singularKronecker (TopCat.of B) ℚ q v) a = _
  rw [show (TopCat.singularKronecker (TopCat.of B) ℚ q v) a = _ from
    TopCat.singularKronecker_singularSlant QCoeff _ _ _ p q n h z u a]
  rw [show (TopCat.of T ⊗ TopCat.of B).singularKronecker ℚ n u = _ from
    TopCat.singularKronecker_naturality swap ℚ n φBT]
  rw [ConcreteCategory.comp_apply, hs, map_zsmul, smul_smul, ← mul_pow]
  simp
  rfl

/-- Extend degreewise by linearity; degrees below the fibre dimension go to zero. -/
def rightSlant (p : ℕ) (z : RationalHomology T p) : Total (B × T) →ₗ[ℚ] Total B :=
  DirectSum.toModule ℚ ℕ _ (fun n => if h : p ≤ n then
    (DirectSum.lof ℚ ℕ (Cohomology B) (n-p)).comp (rightSlantPiece B T p (n-p) n (by omega) z)
    else 0)

/-- A homogeneous input has degree n-p after slant (or vanishes if n < p). -/
theorem rightSlant_pure (p n : ℕ) (z : RationalHomology T p) (v : Cohomology (B × T) n) :
    rightSlant B T p z (DirectSum.of _ n v) ∈
      LinearMap.range (DirectSum.lof ℚ ℕ (Cohomology B) (n-p)) := by
  change rightSlant B T p z (DirectSum.lof ℚ ℕ _ n v) ∈ _
  rw [rightSlant, DirectSum.toModule_lof]
  split
  · exact ⟨_, rfl⟩
  · exact Submodule.zero_mem _

end CartanDetection
