# Conditional Cartan detection (Lean 4.36.0)

The main theorem is `CartanDetection.exists_detecting_cartan_datum` in
[`CartanDetection/DetectingCartanDatum.lean`](CartanDetection/DetectingCartanDatum.lean).
It says: if the orientation input holds, every closed simply connected Riemannian symmetric
space has a symmetric presentation and a Cartan datum for it that detects both degree and
scalar curvature. The orientation input is a theorem argument, not an axiom. The theorem does
not prove it. Dirac operators, indices, comparison maps and K-groups do not appear in the
statement or the proof.

The four central statements follow, each as a Lean declaration and as mathematics.

## Setting

Defined in [GeometryBase](CartanDetection/GeometryBase.lean) (`SymmetricSpace`, `Presentation`),
[DoubleCover](CartanDetection/Lib/DoubleCover.lean) and [SpinCover](CartanDetection/Lib/SpinCover.lean)
(`CoverData`, `spinCover`) and [Datum](CartanDetection/Datum.lean) (`CartanDatum`).

- `X : SymmetricSpace` is a closed (compact, boundaryless), connected and simply connected
  Riemannian manifold `X` of dimension `n`. Every point `x` has an isometric smooth
  involution `s_x` that fixes `x` and has differential `-id` at `x`.
- `P : Presentation X` is a symmetric presentation `X = G/K`. Here `G` is a compact simply
  connected Lie group, `σ` is a smooth involutive automorphism of `G`, and `π : G → X` is a
  smooth surjection. The fibres of `π` are exactly the left cosets of the fixed group
  `K = G^σ`. The data include an `Ad(G)`- and `σ`-invariant inner product `B` on `𝔤`, and
  `π` restricts to an isometry from the `B`-horizontal space onto `T X` (at every point,
  after left translation). Write `𝔤 = 𝔨 ⊕ 𝔭` for the `±1` eigenspaces of `dσ`.
- `spinCover P` is the spin cover `K̂ → K` of the isotropy action `K → SO(𝔭)`. It is a
  compact Lie group `K̂` with a homomorphism `q : K̂ → G` onto `K` whose kernel is `{1, z}`,
  where `z ≠ 1`.
- `D : CartanDatum P` is a Cartan datum, made of:
  - two finite-dimensional smooth unitary representations `W⁰, W¹` of `K̂` on which `z`
    acts by `-1`;
  - a finite ordered family `V_1, …, V_q` of nonzero smooth unitary representations of `G`.

## Scalar detecting

In [Datum.lean](CartanDetection/Datum.lean): [`ScalarDetecting`](CartanDetection/Datum.lean#L136), [`casimirDifference`](CartanDetection/Datum.lean#L132),
[`metricCasimir`](CartanDetection/Datum.lean#L111).

```lean
def ScalarDetecting (D : CartanDatum P) : Prop := (casimirDifference D).IsPositive

def casimirDifference (D : CartanDatum P) : (fullSpace D).Op :=
  ((scalarCurvature X (P.proj 1) / 8 : ℝ) : ℂ) • 1 - metricCasimir D

def metricCasimir (D : CartanDatum P) : (fullSpace D).Op :=
  -∑ i, (infinitesimal D ((metricBasis P).val i)) ^ 2
```

**Mathematical statement.** Let `F_full = (W⁰ ⊕ W¹) ⊗ V_1 ⊗ ⋯ ⊗ V_q`. `K̂` acts on `W⁰ ⊕ W¹`
directly and on each `V_j` through `q : K̂ → K ⊂ G`. Let `e_1, …, e_m` be a basis of `𝔨̂ = Lie(K̂)`
that is orthonormal for the pullback of `B` along `dq`. Let `ρ_*` be the differential of the
action on `F_full`. The **metric Casimir** is

  `C^{F_full} = -∑_i ρ_*(e_i)²`.

`D` is *scalar curvature detecting* if, in the Hermitian operator order,

  `C^{F_full} ≤ (scal_X / 8) · id_{F_full}`,

where `scal_X` is the (constant) scalar curvature of `X`, normalised so that the unit round
`n`-sphere has `scal = n(n-1)`. In Lean, `scal_X` is TauCeti's scalar curvature of the
Levi-Civita connection at the base point `π(1)`. `scalarDetecting_iff_matrix` turns the
condition into positive semidefiniteness of a matrix in any orthonormal basis.

## Degree detecting

In [CharacterClasses.lean](CartanDetection/CharacterClasses.lean): [`DegreeDetecting`](CartanDetection/CharacterClasses.lean#L201), [`detectionClass`](CartanDetection/CharacterClasses.lean#L196),
[`oddProduct`](CartanDetection/CharacterClasses.lean#L193).

```lean
def DegreeDetecting (D : CartanDatum P) : Prop :=
  ∃ (a : ℝ) (u : deRhamCohomology (model X.E) X.M X.dim), a ≠ 0 ∧ IsUnitTopClass u ∧
    detectionClass D = a • DirectSum.of _ X.dim u

def detectionClass (D : CartanDatum P) : deRhamAlgebra (model X.E) X.M :=
  (coverCharacter P D.even - coverCharacter P D.odd) * oddProduct D

def oddProduct (D : CartanDatum P) : deRhamAlgebra (model X.E) X.M :=
  (List.ofFn fun j => cartanPullback P (oddCharacter (D.V j))).prod
```

**Mathematical statement.** All classes live in the total real de Rham cohomology
`H^*(X; ℝ) = ⊕_k H^k_dR(X)` (`TauCeti.deRhamAlgebra`).

- *Graded Chern character.* For a `K̂`-module `W`, `ch(W) ∈ H^even(X; ℝ)` is the class of
  the Chern–Weil form `tr exp(λ F_W)`, where `λ = i/2π`. Here `F_W` is the curvature of the
  canonical connection on `G ×_{K̂} W → X`, with `F(x, y) = -ρ_*([x, y])` on `𝔭`. The form is
  descended from a left-invariant form on `G`.
- *Odd classes.* For a representation `ρ : G → U(V)`, `ch^odd(ρ) ∈ H^odd(G; ℝ)` is the odd
  Chern character of the gauge transformation `g ↦ ρ(g)` of `G × V`. It is represented by
  `∑_k (-1)^(k+1) λ^(k+1) k!/(2k+1)! · tr((ρ⁻¹dρ)^(2k+1))`. The class on `X` is
  `η_V = c^* ch^odd(ρ)`, pulled back along the Cartan embedding `c : X → G`,
  `c(gK) = g σ(g)⁻¹`.

`D` is *degree detecting* if there is a real number `a ≠ 0` with

  `(ch(W⁰) - ch(W¹)) ∪ η_{V_1} ∪ ⋯ ∪ η_{V_q} = a · [X]^*`  in `H^*(X; ℝ)`,

where `[X]^* ∈ H^n(X; ℝ)` is a top class with integral `1` for some orientation of `X`. The
equality holds in the whole total algebra: every component other than the top degree must
vanish.

## Orientation input

In [CharacterClasses.lean](CartanDetection/CharacterClasses.lean): [`OrientationInput`](CartanDetection/CharacterClasses.lean#L211),
[`FundamentalOrientationIdentity`](CartanDetection/CharacterClasses.lean#L206); [`IsOrderedFundamental`](CartanDetection/Lib/Roots.lean#L75) is in
[Roots.lean](CartanDetection/Lib/Roots.lean).

```lean
def OrientationInput : Prop := ∀ (H : CompactLie) [SimplyConnectedSpace H.G]
    (rs : List (UnitaryRep H)), IsOrderedFundamental H rs → FundamentalOrientationIdentity rs

def FundamentalOrientationIdentity {H : CompactLie} (rs : List (UnitaryRep H)) : Prop :=
  ∃ (c : ℝ) (u : deRhamCohomology (model H.E) H.G H.dim), c ≠ 0 ∧ IsUnitTopClass u ∧
    DirectSum.of _ H.dim u = c • (rs.map oddCharacter).prod
```

`IsOrderedFundamental H rs` says that
`rs = [ρ_1, …, ρ_r]` is an ordered list of fundamental representations of `H`. There must be a
maximal torus `T`, a regular element `u₀` of `Lie(T)` that defines the positive roots, an
enumeration `α_1, …, α_r` of the simple roots with coroots `α_j^∨`, and the following for
each `i`: `ρ_i` is irreducible and its highest weight `μ_i` satisfies `μ_i(α_j^∨) = δ_ij`.

**Mathematical statement.** Let `G` be a compact simply connected Lie group of rank `r`.
Choose a maximal torus, a system of positive roots and an ordering `ρ_1, …, ρ_r` of the
fundamental representations. Write `x_i = ch^odd(ρ_i) ∈ H^odd(G; ℝ)`. The orientation
identity asks for a real number `C ≠ 0` with

  `[G]^* = C · x_1 ∪ ⋯ ∪ x_r`  in `H^*(G; ℝ) = ⊕_k H^k(G; ℝ)`,

where `[G]^*` is a top class with integral `1` for some orientation, and the empty product
is `1`. As in degree detection, the equality holds in the total algebra, not only in top
degree. The **orientation input** is this identity for every compact simply connected Lie
group and every ordered fundamental list. Over `ℝ` it follows from the same identity in
rational cohomology, by the de Rham isomorphism.

## Main theorem

In [DetectingCartanDatum.lean](CartanDetection/DetectingCartanDatum.lean): [`exists_detecting_cartan_datum`](CartanDetection/DetectingCartanDatum.lean#L26).

```lean
theorem exists_detecting_cartan_datum (h : OrientationInput) (X : SymmetricSpace) :
    ∃ (P : Presentation X) (D : CartanDatum P), DegreeDetecting D ∧ ScalarDetecting D
```

**Mathematical statement.** Assume the orientation input holds. Then every closed simply
connected Riemannian symmetric space `X` has the following:

- a symmetric presentation `X = G/K`, with `G` compact and simply connected, and an invariant
  inner product on `𝔤` that induces the given metric of `X`;
- a Cartan datum `(W⁰, W¹; V_1, …, V_q)` for this presentation that is both degree detecting
  and scalar curvature detecting.

The proof applies the orientation input only to the presentation group `G` and the
fundamental list chosen in the construction. The scalar side does not use the orientation
input.

## Build

```sh
cd lean
lake exe cache get  # download compiled Mathlib; run before the first build or opening files in VS Code
lake build
```

With elan installed, `lean-toolchain` selects **Lean v4.36.0**. `lake-manifest.json` locks
TauCeti and its matching mathlib revision; there are no machine-local dependency paths.
`lake build` elaborates the target without `sorry`. `#print axioms
CartanDetection.exists_detecting_cartan_datum` reports only `propext`,
`Classical.choice` and `Quot.sound`.

## Reading the target

Start with [DetectingCartanDatum](CartanDetection/DetectingCartanDatum.lean). Its statement
uses three definition modules:

- [GeometryBase](CartanDetection/GeometryBase.lean): `SymmetricSpace` and `Presentation`.
- [Datum](CartanDetection/Datum.lean): `CartanDatum` and `ScalarDetecting`.
- [CharacterClasses](CartanDetection/CharacterClasses.lean): `OrientationInput` and `DegreeDetecting` in real de Rham cohomology.

The supporting definitions and proofs are in [`CartanDetection/Lib/`](CartanDetection/Lib/).

## Proof outline

1. **Presentation** (`presentation_exists`, [Geometry](CartanDetection/Lib/Geometry.lean)).
   The transitive compact isometry group is built as a Lie group and lifted to its simply
   connected cover, together with the involution. The fixed group is shown to be connected.
   The invariant metric is then calibrated to the metric of `X`.
2. **Construction** (`construction P`, [ConstructionDef](CartanDetection/Lib/ConstructionDef.lean)).
   This step chooses a maximal torus `T_K` of `K` and the maximal torus of `G` containing it.
   It takes the fundamental representations of `G` and the involution `τ` of that list induced
   by `σ`, and picks one odd factor `V_j` from each two-element `τ`-orbit. `W⁰ - W¹` comes from
   expanding the restricted character Jacobian into Weyl numerators of `K`.
3. **Degree detection from the orientation identity** (`degreeDetecting_of_orientation`).
   Pull the orientation identity back along the twisted Weyl map
   `Ψ : G/T_K × T_K → G`, `(gT_K, t) ↦ g t σ(g)⁻¹`, which has nonzero degree. The product
   formula then rewrites the pullback of the odd characters as a Jacobian determinant. The
   character identity turns it into `ch(Δ_K) · (ch(W⁰) - ch(W¹))`. Integrating over the fibre
   of `G/T_K → X` produces a nonzero Euler constant.
4. **Scalar detection** (`constructed_scalarDetecting`). Highest-weight reduction bounds the
   metric Casimir by `⟨μ, μ + 2ρ⟩` over the weights `μ` of `F_full`. The weight-hull inclusion
   places these weights in the convex hull of the spin weights of `𝔭`. The spin-weight bound
   `⟨μ, μ + 2ρ⟩ ≤ scal_X / 8` holds on that hull, because the spin Casimir is
   `⅛ ∑ ‖[e_i, e_j]‖²` and O'Neill's formula gives `scal_X = ∑ ‖[e_i, e_j]‖²`.

## File map

| Area | Files | Content |
|---|---|---|
| Presentation | [Geometry](CartanDetection/Lib/Geometry.lean), [SmoothReflection](CartanDetection/Lib/SmoothReflection.lean), [IsometryAtlas](CartanDetection/Lib/IsometryAtlas.lean), [LiftedPair](CartanDetection/Lib/LiftedPair.lean), [LiftedCartan](CartanDetection/Lib/LiftedCartan.lean), [ReflectionPoles](CartanDetection/Lib/ReflectionPoles.lean), [OrbitMetric](CartanDetection/Lib/OrbitMetric.lean), [LiftedCompact](CartanDetection/Lib/LiftedCompact.lean), [DeckPeriod](CartanDetection/Lib/DeckPeriod.lean), [RealPeriods](CartanDetection/Lib/RealPeriods.lean), [MetricExtension](CartanDetection/Lib/MetricExtension.lean), [LiftedCalibration](CartanDetection/Lib/LiftedCalibration.lean) | The point symmetries are jointly smooth. The isometry component is a compact Lie group, and its simply connected cover carries a lifted involution and a surjective orbit map. The covering kernel has trivial real periods, which gives compactness upstairs. An invariant metric is extended and calibrated to the metric of `X`. |
| Fixed-group connectedness | [FixedConnected](CartanDetection/Lib/FixedConnected.lean), [LiftedFixed](CartanDetection/Lib/LiftedFixed.lean), [NormalizedRoots](CartanDetection/Lib/NormalizedRoots.lean), [CorootPeriods](CartanDetection/Lib/CorootPeriods.lean), [OrdinaryWallImages](CartanDetection/Lib/OrdinaryWallImages.lean), Polar*/Radial*/Wall* files | For an involution of a compact simply connected group, the fixed group is connected. The proof uses polar coordinates on a maximal flat, thinness of the wall images, simply connected coroot periods and a loop-contraction argument. The proof is in the namespace `CartanDetection.Helgason`. |
| Cartan datum | [Datum](CartanDetection/Datum.lean), [Isotropy](CartanDetection/Lib/Isotropy.lean), [IsotropyAction](CartanDetection/Lib/IsotropyAction.lean), [SpinCover](CartanDetection/Lib/SpinCover.lean), [CoverDifferential](CartanDetection/Lib/CoverDifferential.lean) | Smooth unitary representations, the full action and its metric Casimir. The isotropy action on `𝔭` and its spin double cover (`{±1}` in rank zero) are constructed, and the cover differential is shown to be injective. |
| Character classes | [CharacterClasses](CartanDetection/CharacterClasses.lean), [OddChernClosed](CartanDetection/Lib/OddChernClosed.lean), [OddChernCalculus](CartanDetection/Lib/OddChernCalculus.lean), [GradedDifferential](CartanDetection/Lib/GradedDifferential.lean), [FormAlgebra](CartanDetection/Lib/FormAlgebra.lean), [ChernWeil](CartanDetection/Lib/ChernWeil.lean), [Transgression](CartanDetection/Lib/Transgression.lean), [InvariantForms](CartanDetection/Lib/InvariantForms.lean), [CharacterInvariance](CartanDetection/Lib/CharacterInvariance.lean) | The transgression forms are closed. The odd character is natural under pullback, additive, multiplicative on products of gauge transformations and primitive. Chern–Weil traces are closed and gauge invariant. The Chern–Weil forms on `X` are smooth and closed. |
| Construction | [Construction](CartanDetection/Lib/Construction.lean), [IsotropyTorus](CartanDetection/Lib/IsotropyTorus.lean), [AmbientTorus](CartanDetection/Lib/AmbientTorus.lean), [FundamentalList](CartanDetection/Lib/FundamentalList.lean), [InvolutionData](CartanDetection/Lib/InvolutionData.lean), [FundamentalModules](CartanDetection/Lib/FundamentalModules.lean), [WeylInvariance](CartanDetection/Lib/WeylInvariance.lean), [KRootPairing](CartanDetection/Lib/KRootPairing.lean), [WeylNumerators](CartanDetection/Lib/WeylNumerators.lean), [ReductiveModules](CartanDetection/Lib/ReductiveModules.lean), [CoverModules](CartanDetection/Lib/CoverModules.lean), Cover*, [ConstructionAssembly](CartanDetection/Lib/ConstructionAssembly.lean), [ConstructionDef](CartanDetection/Lib/ConstructionDef.lean) | Tori, fundamental lists, the involution of the fundamental list, the Weyl denominator and numerators of `K`, and integration of highest weight modules to the spin cover. Assembles `exists_construction` and `construction P`. |
| Twisted Weyl map | [TwistedWeylLinear](CartanDetection/Lib/TwistedWeylLinear.lean), [TwistedWeylVolume](CartanDetection/Lib/TwistedWeylVolume.lean), [TwistedWeylDegree](CartanDetection/Lib/TwistedWeylDegree.lean), [TwistedPullback](CartanDetection/Lib/TwistedPullback.lean), [InvolutionOrbits](CartanDetection/Lib/InvolutionOrbits.lean), [OrbitProduct](CartanDetection/Lib/OrbitProduct.lean) | `Ψ` has positive degree. `Ψ^* ch^odd(ρ) = κ^* ch^odd(ρ) + p₁^* π^* c^* ch^odd(ρ)`. The pullback of the product of all fundamental odd characters factors over `τ`-orbits. |
| Product formula and character identity | [ProductFormula](CartanDetection/Lib/ProductFormula.lean), [JacobianDescent](CartanDetection/Lib/JacobianDescent.lean), [WeightTransgression](CartanDetection/Lib/WeightTransgression.lean), [WeightDecomposition](CartanDetection/Lib/WeightDecomposition.lean), [FlagWeights](CartanDetection/Lib/FlagWeights.lean), [ChernHom](CartanDetection/Lib/ChernHom.lean), [CharacterForms](CartanDetection/Lib/CharacterForms.lean), [FlagIdentity](CartanDetection/Lib/FlagIdentity.lean), [CoverCharacterFlag](CartanDetection/Lib/CoverCharacterFlag.lean) | The product of the conjugation classes equals `det(C_{j,l})` times the torus volume. The entries are written through weights, and the character identity `c · det(C) = ch(Δ_K) · (ch(W⁰) - ch(W¹))` holds on `G/T_K`. |
| Degree assembly | [EulerConstant](CartanDetection/Lib/EulerConstant.lean), [InvariantClasses](CartanDetection/Lib/InvariantClasses.lean), [TopIntegral](CartanDetection/Lib/TopIntegral.lean), [ProductIntegral](CartanDetection/Lib/ProductIntegral.lean), [DegreeAssembly](CartanDetection/Lib/DegreeAssembly.lean) | `∫_{G/T_K} ch(Δ_K) · π^*z = w · ∫_X z` with `w ≠ 0`. Invariant classes are used to kill the components outside top degree. `degreeDetecting_of_euler` assembles the degree side. |
| Scalar side | [Scalar](CartanDetection/Lib/Scalar.lean), [ToralCasimir](CartanDetection/Lib/ToralCasimir.lean), [CasimirTransport](CartanDetection/Lib/CasimirTransport.lean), [SpinCasimir](CartanDetection/Lib/SpinCasimir.lean), [SymmetricCurvature](CartanDetection/Lib/SymmetricCurvature.lean), [SupportBounds](CartanDetection/Lib/SupportBounds.lean), [WeightHull](CartanDetection/Lib/WeightHull.lean), [ScalarConstructed](CartanDetection/Lib/ScalarConstructed.lean) | Highest-weight reduction of the Casimir, the spin Casimir `⅛ ∑ ‖[e_i, e_j]‖²`, `scal = ∑ ‖[e_i, e_j]‖²` via O'Neill, the spin-weight bound, the weight-hull inclusion and `constructed_scalarDetecting`. |
| Rational infrastructure | [Cohomology](CartanDetection/Lib/Cohomology.lean), [RationalCohomology](CartanDetection/Lib/RationalCohomology.lean), [CoverCharacter](CartanDetection/Lib/CoverCharacter.lean), [RightSlant](CartanDetection/Lib/RightSlant.lean), [TorusCircuit](CartanDetection/Lib/TorusCircuit.lean), Weyl*, [CharacterJacobian](CartanDetection/Lib/CharacterJacobian.lean), [FlagManifold](CartanDetection/Lib/FlagManifold.lean), [Gysin](CartanDetection/Lib/Gysin.lean) | Rational-cohomology versions of the detection predicates and characters (namespace `CartanDetection.Rational`). The target does not use them; they are kept in the build so they stay checked. |

## Conventions

- Classes are formed with `closedClass` / `roughClass`, which are zero on forms that are not
  smooth and closed. Both guards are discharged, by `oddCharacter_closed` and
  `roughClass_characterForm`.
- Wedges use Lee's determinant normalization.
- `IsUnitTopClass u` means that `u` is the class of a closed top form with integral `1` for
  some orientation. A nonzero real constant absorbs changes of orientation and of
  factor-order sign. It does not permit changing the representations.
- Manifold models and representation carriers have no chosen coordinates. Cohomological
  dimensions are `Module.finrank`. The Lie algebra basis in the Casimir contraction is
  auxiliary, not a field of the presentation.
- In the transfer lemmas only nonvanishing is kept, not the exact signed factor `±2^q` or the
  Weyl-group order, since nonvanishing is all the deduction uses.
