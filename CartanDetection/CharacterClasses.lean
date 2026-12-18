module
public import CartanDetection.Lib.SymmetricCurvature
public import TauCeti.Geometry.Manifold.DeRham.Algebra
public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Descent
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm

/-! Chern–Weil representatives in real de Rham cohomology.

* The odd Chern character of a gauge transformation `γ` is the transgression form
  `Σₖ (-1)^(k+1) λ^(k+1) k!/(2k+1)! · tr((γ⁻¹dγ)^(2k+1))`, `λ = i/2π` (the Chern–Simons
  transgression along the path `d + tγ⁻¹dγ`). On the circle with `γ = id` it is `dθ/2π`.
* The even character of a module `W` of the spin isotropy cover is the Chern–Weil form
  `tr exp(λ ρ_*(Ω))` of the canonical connection of `G → X`, whose curvature on horizontal
  vectors is `Ω(x,y) = -[x,y]`. It is the `G`-invariant form on `X` descended from a
  left-invariant form on `G`.

Wedges use Lee's determinant normalization, so `θ^m(v) = Σ_σ sgn σ · θ(v_σ1)⋯θ(v_σm)`.
Classes of forms that are not smooth and closed are zero by convention; the forms defined here
are smooth and closed, as proved in `oddCharacter_closed` and `roughClass_characterForm`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module
open scoped Manifold ContDiff
namespace CartanDetection

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The class of a smooth form; zero unless the form is closed. -/
def closedClass {k : ℕ} (φ : SmoothForm I M ℝ k) : deRhamCohomology I M k := by
  classical
  exact if h : φ ∈ closedForms I M k then deRhamCohomology.mk I k ⟨φ, h⟩ else 0

/-- The class of a rough form; zero unless the form is smooth and closed. -/
def roughClass {k : ℕ} (φ : RoughForm I M ℝ k) : deRhamCohomology I M k := by
  classical
  exact if h : IsSmoothForm I ∞ φ then closedClass ⟨φ, h.mem_smoothBundleForms⟩ else 0

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Real-bilinear multiplication of complex endomorphisms. -/
def mulR : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) :=
  (ContinuousLinearMap.mul ℂ (V →L[ℂ] V)).bilinearRestrictScalars ℝ

/-- `A ↦ Re (c · tr A)`. -/
def reTrace (c : ℂ) : (V →L[ℂ] V) →L[ℝ] ℝ :=
  Complex.reCLM ∘L ((c • ((LinearMap.trace ℂ V).comp
    (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap).restrictScalars ℝ)

/-- `λ = i/2π`. -/
def chernScale : ℂ := Complex.I / (2 * Real.pi)

/-- The coefficient of `tr((γ⁻¹dγ)^(2k+1))` in the transgression form. -/
def oddCoefficient (k : ℕ) : ℂ :=
  (-1) ^ (k + 1) * chernScale ^ (k + 1) * (k.factorial / (2 * k + 1).factorial : ℚ)

/-- The coefficient of `tr(F^k)` in `tr exp(λF)`. -/
def evenCoefficient (k : ℕ) : ℂ := chernScale ^ k * ((k.factorial : ℚ)⁻¹ : ℚ)

abbrev EndMap (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  C^∞⟮I, M; 𝓘(ℝ, V →L[ℂ] V), V →L[ℂ] V⟯

/-- `γ⁻¹dγ`, with the pointwise inverse supplied as a second smooth map. -/
def logDerivative (γ γi : EndMap I M V) : SmoothForm I M (V →L[ℂ] V) 1 :=
  LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M (V →L[ℂ] V) q)
    (show 0 + (0 + 1) = 1 by omega)
    (SmoothForm.wedgeWith mulR (SmoothForm.ofFunction γi)
      (mextDerivₗ I 0 (SmoothForm.ofFunction γ)))

/-- The constant zero-form `1`. -/
def oneForm : SmoothForm I M (V →L[ℂ] V) 0 :=
  SmoothForm.ofFunction (⟨fun _ => 1, contMDiff_const⟩ : EndMap I M V)

/-- Wedge powers of an endomorphism-valued one-form. -/
def endPow (θ : SmoothForm I M (V →L[ℂ] V) 1) : (m : ℕ) → SmoothForm I M (V →L[ℂ] V) m
  | 0 => oneForm
  | m + 1 => SmoothForm.wedgeWith mulR (endPow θ m) θ

/-- The degree `2k+1` part of the transgression form of `γ`. -/
def oddChernForm (γ γi : EndMap I M V) (k : ℕ) : SmoothForm I M ℝ (2 * k + 1) :=
  SmoothForm.mapCoeff (reTrace (oddCoefficient k)) (endPow (logDerivative γ γi) (2 * k + 1))

variable [FiniteDimensional ℝ E]

/-- The odd Chern character of the gauge transformation `γ` in the de Rham algebra. -/
def oddChernClass (γ γi : EndMap I M V) : deRhamAlgebra I M :=
  ∑ k ∈ Finset.range (finrank ℝ E + 1),
    DirectSum.of _ (2 * k + 1) (closedClass (oddChernForm γ γi k))

/-- Pullback on the de Rham algebra. -/
def pullback {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] (f : M → M') (hf : ContMDiff I I' ∞ f) :
    deRhamAlgebra I' M' →ₗ[ℝ] deRhamAlgebra I M :=
  DirectSum.lmap (fun k => deRhamCohomology.map f hf k)

/-- A top class with integral one for some orientation: `[M]^*` up to the choice of
orientation. -/
def IsUnitTopClass (u : deRhamCohomology I M (finrank ℝ E)) : Prop :=
  ∃ (o : Manifold.Orientation I M (Fin (finrank ℝ E))) (φ : closedForms I M (finrank ℝ E)),
    u = deRhamCohomology.mk I _ φ ∧ integralTopForm o φ.1.1 = 1

end General

/-! ### The odd character of a unitary representation -/

/-- The odd Chern character of `ρ`, viewed as a gauge transformation of `G × V`. -/
def oddCharacter {H : CompactLie} (ρ : UnitaryRep H) : deRhamAlgebra (model H.E) H.G :=
  oddChernClass ⟨ρ.act, ρ.smooth⟩ ⟨fun g => ρ.act g⁻¹, ρ.smooth.comp (contMDiff_inv _ _)⟩

/-! ### The Chern–Weil character of a covering-group module -/

section ChernWeil
variable {X : SymmetricSpace} (P : Presentation X)

/-- The projection of `𝔤` onto the `-1` eigenspace `𝔭` of `dσ`. -/
def tangentProjection : P.group.E →L[ℝ] P.group.E :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ P.group.E - dsigma P)

/-- A linear left inverse of the differential of the covering `K̂ → G`. -/
def coverInverse : P.group.E →L[ℝ] (spinCover P).H.E :=
  (Classical.choose ((coverD P).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (coverD_injective P)))).toContinuousLinearMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold in
/-- The Lie bracket of `𝔤` as a continuous bilinear map. -/
def bracketL : P.group.E →L[ℝ] P.group.E →L[ℝ] P.group.E :=
  (LinearMap.mk₂ ℝ (groupBracket P.group)
    (fun (x y z : GroupLieAlgebra (model P.group.E) P.group.G) => add_lie x y z)
    (fun (c : ℝ) (x y : GroupLieAlgebra (model P.group.E) P.group.G) => smul_lie c x y)
    (fun (x y z : GroupLieAlgebra (model P.group.E) P.group.G) => lie_add x y z)
    (fun (c : ℝ) (x y : GroupLieAlgebra (model P.group.E) P.group.G) => lie_smul c x y)).toContinuousBilinearMap

variable (W : UnitaryRep (spinCover P).H)

/-- `(a,b) ↦ -½ ρ_*([a,b])`; its paired wedge with the horizontal projection is the
curvature `F(x,y) = -ρ_*([x_𝔭,y_𝔭])` of the canonical connection on `G ×_K W`. -/
def curvaturePairing : P.group.E →L[ℝ] P.group.E →L[ℝ] (W.V →L[ℂ] W.V) :=
  (ContinuousLinearMap.compL ℝ P.group.E P.group.E (W.V →L[ℂ] W.V)
    ((-(2 : ℝ)⁻¹) • (mfderiv (model (spinCover P).H.E) 𝓘(ℝ, W.V →L[ℂ] W.V) W.act 1 ∘L
      coverInverse P))) ∘L bracketL P

/-- The curvature of the canonical connection at the identity, as an alternating map on `𝔤`. -/
def curvature : P.group.E [⋀^Fin (1 + 1)]→L[ℝ] (W.V →L[ℂ] W.V) :=
  ContinuousAlternatingMap.pairedWedge (curvaturePairing P W) (curvaturePairing P W).continuous₂
    (ContinuousAlternatingMap.ofSubsingleton ℝ P.group.E P.group.E (0 : Fin 1)
      (tangentProjection P))
    (ContinuousAlternatingMap.ofSubsingleton ℝ P.group.E P.group.E (0 : Fin 1)
      (tangentProjection P))

/-- Wedge powers of the curvature. -/
def curvaturePow : (k : ℕ) → P.group.E [⋀^Fin (2 * k)]→L[ℝ] (W.V →L[ℂ] W.V)
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ P.group.E (Fin 0) 1
  | k + 1 => ContinuousAlternatingMap.pairedWedge mulR (mulR (V := W.V)).continuous₂
      (curvaturePow k) (curvature P W)

/-- The degree `2k` part of `tr exp(λF)` at the identity. -/
def characterAlt (k : ℕ) : P.group.E [⋀^Fin (2 * k)]→L[ℝ] ℝ :=
  (reTrace (evenCoefficient k)).compContinuousAlternatingMap (curvaturePow P W k)

/-- The left-invariant form on `G` with a given value at the identity. -/
def leftInvariantForm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (H : CompactLie) (β : H.E [⋀^Fin k]→L[ℝ] F) : RoughForm (model H.E) H.G F k :=
  fun g => β.compContinuousLinearMap
    (mfderiv (model H.E) (model H.E) (fun h : H.G => g⁻¹ * h) g)

/-- The degree `2k` Chern–Weil form of `W` on `X`. -/
def characterForm (k : ℕ) : RoughForm (model X.E) X.M ℝ (2 * k) :=
  RoughForm.descendedForm (I := model P.group.E) (model X.E) P.proj
    (leftInvariantForm P.group (characterAlt P W k))

/-- The Chern–Weil character of the covering-group module `W` in the de Rham algebra. -/
def coverCharacter : deRhamAlgebra (model X.E) X.M :=
  ∑ k ∈ Finset.range (X.dim + 1), DirectSum.of _ (2 * k) (roughClass (characterForm P W k))

end ChernWeil

/-! ### Degree detection -/

variable {X : SymmetricSpace} {P : Presentation X}

def cartanPullback (P : Presentation X) :
    deRhamAlgebra (model P.group.E) P.group.G →ₗ[ℝ] deRhamAlgebra (model X.E) X.M :=
  pullback (cartanMap P).val (cartanMap_smooth P)

/-- The product of the pulled-back odd classes `η_{V_j}`, in increasing index order. -/
def oddProduct (D : CartanDatum P) : deRhamAlgebra (model X.E) X.M :=
  (List.ofFn fun j => cartanPullback P (oddCharacter (D.V j))).prod

def detectionClass (D : CartanDatum P) : deRhamAlgebra (model X.E) X.M :=
  (coverCharacter P D.even - coverCharacter P D.odd) * oddProduct D

/-- Degree detection with real coefficients: the detection class is a nonzero multiple of a
unit top class. -/
def DegreeDetecting (D : CartanDatum P) : Prop :=
  ∃ (a : ℝ) (u : deRhamCohomology (model X.E) X.M X.dim), a ≠ 0 ∧ IsUnitTopClass u ∧
    detectionClass D = a • DirectSum.of _ X.dim u

/-- The orientation identity for an ordered list of representations, with a real constant. -/
def FundamentalOrientationIdentity {H : CompactLie} (rs : List (UnitaryRep H)) : Prop :=
  ∃ (c : ℝ) (u : deRhamCohomology (model H.E) H.G H.dim), c ≠ 0 ∧ IsUnitTopClass u ∧
    DirectSum.of _ H.dim u = c • (rs.map oddCharacter).prod

/-- The orientation identity for every ordered fundamental list, in de Rham cohomology. The main
theorem does not assume this and it is not proved in this generality: only the lists of a
`FundamentalData` are covered, by `fundamentalOrientationIdentity_of_fundamentalData`. -/
def OrientationInput : Prop := ∀ (H : CompactLie) [SimplyConnectedSpace H.G]
    (rs : List (UnitaryRep H)), IsOrderedFundamental H rs → FundamentalOrientationIdentity rs

end CartanDetection
