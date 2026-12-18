# Cartan detection

This repository contains a formalization in [Lean 4](https://lean-lang.org) of Theorem 3.1 in the paper *Scalar curvature rigidity
for compact symmetric spaces* by Simone Cecchini, Samuel Lockman, Thomas Tony and Rudolf
Zeidler.

The main theorem is `CartanDetection.exists_detecting_cartan_datum` in
[`CartanDetection/DetectingCartanDatum.lean`](CartanDetection/DetectingCartanDatum.lean).
It says: every closed simply connected Riemannian symmetric space has a symmetric presentation
and a *Cartan datum* for it that is both *degree- and scalar curvature detecting* in the sense of Definition 2.8 of the paper.
This represents the main representation-theoretic calculation input of the paper.

> **Theorem 3.1.** Let $X$ be a closed simply-connected Riemannian symmetric space. Then there
> exists a symmetric presentation $X = G/K$ admitting a degree- and scalar-curvature-detecting
> Cartan datum.

The formalization contains no `sorry` and uses no axioms beyond Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`). It was obtained semi-automatically via LLM coding tools.
The main theorem and the definitions shown in this README have been reviewed manually against the intent of the paper. 
However, the definitions they depend on have not all been reviewed systematically by hand; these include definitions from the experimental [TauCeti](https://github.com/TauCetiProject/TauCeti) library.

**Known differences from the paper**

- *Scope.* Only Theorem 3.1 is formalized. The Cartan criterion of Section 2 (Dirac operators,
  index theory) and the reduction of the main theorem to the simply connected case in Section 4
  are not.
- *Orientation identity.* The paper proves the identity
  $[G]^* = C \cdot \mathrm{ch}^{\mathrm{odd}}(\rho_1) \smile \cdots \smile \mathrm{ch}^{\mathrm{odd}}(\rho_r)$
  (Lemma 3.13) with the Atiyah–Hodgkin theorem and the Chern character isomorphism in
  K-theory. The formalization proves it without K-theory: it runs the degree-detection
  argument for the trivial presentation $H/H$ of a point (step 4 of the proof outline below).
  It proves it only for the fundamental lists that the construction produces.
- *Symmetric presentation.* The paper takes as standard that $X$ has a presentation $X = G/K$
  with $G$ compact and simply connected and $K = G^\sigma$. The formalization constructs it from
  the point symmetries of $X$. This includes the connectedness of the fixed group and the
  calibration of the invariant inner product to the metric of $X$. Section 2 of the paper allows
  more general presentations, with $G$ compact connected and
  $(G^\sigma)^0 \subseteq K \subseteq G^\sigma$. `Presentation` covers only the case of
  Section 3.2, where $G$ is simply connected and $K = G^\sigma$.
- *Characteristic classes.* The paper defines $\eta_V$ through the clutching construction in
  $K^{-1}(X)$, and $\mathrm{ch}(W)$ through the Chern–Weil homomorphism of $G \to X$. The
  formalization works with explicit differential forms in de Rham cohomology. The odd character
  is a transgression form on $G$, pulled back along the Cartan embedding. The Chern–Weil form
  is descended from a left-invariant form on $G$. That these forms represent the paper's
  classes is not formalized. It rests on three standard facts: the transgression form represents
  the clutching-defined odd Chern character, with the normalization in which $z \mapsto z$ on
  $S^1$ has integral $1$; the Chern–Weil class does not depend on the connection, so the
  canonical connection of $G \to X$ may be used; and de Rham cohomology agrees with
  $H^*(X; \mathbb R)$.
- *Orientation.* In the paper $X$ is oriented and $[X]^*$ is its orientation class. In the
  formalization $X$ carries no orientation, and degree detection asks for a top class with
  integral $1$ for some orientation. The sign is absorbed into the constant $a$.
- *Cartan datum.* The odd factors $V_j$ form an ordered family instead of a family indexed by a
  finite set. The reordering sign is absorbed into the constant $a$. The graded module $W$ is
  given as the pair $(W^0, W^1)$.

The four central statements follow, each as a Lean declaration and as mathematics.

## Setting

Defined in [GeometryBase](CartanDetection/GeometryBase.lean) (`SymmetricSpace`, `Presentation`),
[DoubleCover](CartanDetection/Lib/DoubleCover.lean) and [SpinCover](CartanDetection/Lib/SpinCover.lean)
(`CoverData`, `spinCover`) and [Datum](CartanDetection/Datum.lean) (`CartanDatum`).

- `X : SymmetricSpace` is a closed (compact, boundaryless), connected and simply connected
  Riemannian manifold $X$ of dimension $n$. Every point $x$ has an isometric smooth involution
  $s_x$ that fixes $x$ and has differential $-\mathrm{id}$ at $x$.
- `P : Presentation X` is a symmetric presentation $X = G/K$. Here $G$ is a compact simply
  connected Lie group, $\sigma$ is a smooth involutive automorphism of $G$, and
  $\pi : G \to X$ is a smooth surjection. The fibres of $\pi$ are exactly the left cosets of
  the fixed group $K = G^\sigma$. The data include an $\mathrm{Ad}(G)$- and $\sigma$-invariant
  inner product $B$ on $\mathfrak g$, and $\pi$ restricts to an isometry from the
  $B$-horizontal space onto $TX$ (at every point, after left translation). Write
  $\mathfrak g = \mathfrak k \oplus \mathfrak p$ for the $\pm 1$ eigenspaces of $d\sigma$.
- `spinCover P` is the spin cover $\widehat K \to K$ of the isotropy action
  $K \to \mathrm{SO}(\mathfrak p)$. It is a compact Lie group $\widehat K$ with a homomorphism
  $q : \widehat K \to G$ onto $K$ whose kernel is $\{1, z\}$, where $z \neq 1$.
- `D : CartanDatum P` is a Cartan datum, made of:
  - two finite-dimensional smooth unitary representations $W^0, W^1$ of $\widehat K$ on which
    $z$ acts by $-1$;
  - a finite ordered family $V_1, \dots, V_q$ of nonzero smooth unitary representations of $G$.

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

**Mathematical statement.** Let $F_{\mathrm{full}} = (W^0 \oplus W^1) \otimes V_1 \otimes \cdots \otimes V_q$.
$\widehat K$ acts on $W^0 \oplus W^1$ directly and on each $V_j$ through
$q : \widehat K \to K \subset G$. Let $e_1, \dots, e_m$ be a basis of
$\widehat{\mathfrak k} = \mathrm{Lie}(\widehat K)$ that is orthonormal for the pullback of $B$
along $dq$. Let $\rho_*$ be the differential of the action on $F_{\mathrm{full}}$. The
**metric Casimir** is

$$
C^{F_{\mathrm{full}}} = -\sum_i \rho_*(e_i)^2.
$$

$D$ is *scalar curvature detecting* if, in the Hermitian operator order,

$$
C^{F_{\mathrm{full}}} \leq \frac{\mathrm{scal}_X}{8} \, \mathrm{id}_{F_{\mathrm{full}}},
$$

where $\mathrm{scal}_X$ is the (constant) scalar curvature of $X$, normalised so that the unit
round $n$-sphere has $\mathrm{scal} = n(n-1)$. In Lean, $\mathrm{scal}_X$ is TauCeti's scalar
curvature of the Levi-Civita connection at the base point $\pi(1)$.
`scalarDetecting_iff_matrix` turns the condition into positive semidefiniteness of a matrix
in any orthonormal basis.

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
$H^*(X; \mathbb R) = \bigoplus_k H^k_{\mathrm{dR}}(X)$ (`TauCeti.deRhamAlgebra`).

- *Graded Chern character.* For a $\widehat K$-module $W$, $\mathrm{ch}(W) \in H^{\mathrm{even}}(X; \mathbb R)$
  is the class of the Chern–Weil form $\mathrm{tr} \exp(\lambda F_W)$, where
  $\lambda = \frac{i}{2\pi}$. Here $F_W$ is the curvature of the canonical connection on
  $G \times_{\widehat K} W \to X$, with $F(x, y) = -\rho_*([x, y])$ on $\mathfrak p$. The form
  is descended from a left-invariant form on $G$.
- *Odd classes.* For a representation $\rho : G \to U(V)$,
  $\mathrm{ch}^{\mathrm{odd}}(\rho) \in H^{\mathrm{odd}}(G; \mathbb R)$ is the odd Chern
  character of the gauge transformation $g \mapsto \rho(g)$ of $G \times V$. It is represented by

  $$
  \sum_k (-1)^{k+1} \lambda^{k+1} \frac{k!}{(2k+1)!} \mathrm{tr}\bigl((\rho^{-1} d\rho)^{2k+1}\bigr).
  $$

  The class on $X$ is $\eta_V = c^* \mathrm{ch}^{\mathrm{odd}}(\rho)$, pulled back along the
  Cartan embedding $c : X \to G$, $c(gK) = g\,\sigma(g)^{-1}$.

$D$ is *degree detecting* if there is a real number $a \neq 0$ with

$$
\bigl(\mathrm{ch}(W^0) - \mathrm{ch}(W^1)\bigr) \smile \eta_{V_1} \smile \cdots \smile \eta_{V_q} = a \cdot [X]^* \quad \text{in } H^*(X; \mathbb R),
$$

where $[X]^* \in H^n(X; \mathbb R)$ is a top class with integral $1$ for some orientation of
$X$. The equality holds in the whole total algebra: every component other than the top degree
must vanish.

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

`IsOrderedFundamental H rs` says that `rs` $= [\rho_1, \dots, \rho_r]$ is an ordered list of
fundamental representations of `H`. There must be a maximal torus $T$, a regular element
$u_0 \in \mathrm{Lie}(T)$ that defines the positive roots, an enumeration
$\alpha_1, \dots, \alpha_r$ of the simple roots with coroots $\alpha_j^\vee$, and the following
for each $i$: $\rho_i$ is irreducible and its highest weight $\mu_i$ satisfies
$\mu_i(\alpha_j^\vee) = \delta_{ij}$.

**Mathematical statement.** Let $G$ be a compact simply connected Lie group of rank $r$.
Choose a maximal torus, a system of positive roots and an ordering $\rho_1, \dots, \rho_r$ of
the fundamental representations. Write $x_i = \mathrm{ch}^{\mathrm{odd}}(\rho_i) \in H^{\mathrm{odd}}(G; \mathbb R)$.
The orientation identity asks for a real number $C \neq 0$ with

$$
[G]^* = C \cdot x_1 \smile \cdots \smile x_r \quad \text{in } H^*(G; \mathbb R) = \bigoplus_k H^k(G; \mathbb R),
$$

where $[G]^*$ is a top class with integral $1$ for some orientation, and the empty product
is $1$. As in degree detection, the equality holds in the total algebra, not only in top
degree. The **orientation input** is this identity for every compact simply connected Lie
group and every ordered fundamental list. Over $\mathbb R$ it follows from the same identity
in rational cohomology, by the de Rham isomorphism.

The main theorem does not assume the orientation input. It needs the identity only for the
fundamental lists produced by the construction, and these are covered by
[`fundamentalOrientationIdentity_of_fundamentalData`](CartanDetection/OrientationIdentity.lean#L24):
the identity holds for the list of a `FundamentalData H T u₀`, for every compact simply connected
`H`, maximal torus `T` and regular `u₀`. `OrientationInput` itself, which ranges over all
`IsOrderedFundamental` lists, is not proved in Lean.

```lean
theorem fundamentalOrientationIdentity_of_fundamentalData (H : CompactLie)
    [SimplyConnectedSpace H.G] {T : Subgroup H.G} (hT : IsMaximalTorus T) {u₀ : subgroupLie H T}
    (hreg : ∀ α ∈ adjointRoots H T ⊤, α u₀ ≠ 0) (d : FundamentalData H T u₀) :
    FundamentalOrientationIdentity (List.ofFn d.rep)
```

## Main theorem

In [DetectingCartanDatum.lean](CartanDetection/DetectingCartanDatum.lean): [`exists_detecting_cartan_datum`](CartanDetection/DetectingCartanDatum.lean#L31).

```lean
theorem exists_detecting_cartan_datum (X : SymmetricSpace) :
    ∃ (P : Presentation X) (D : CartanDatum P), DegreeDetecting D ∧ ScalarDetecting D
```

**Mathematical statement.** Every closed simply connected Riemannian symmetric space $X$ has
the following:

- a symmetric presentation $X = G/K$, with $G$ compact and simply connected, and an invariant
  inner product on $\mathfrak g$ that induces the given metric of $X$;
- a Cartan datum $(W^0, W^1; V_1, \dots, V_q)$ for this presentation that is both degree
  detecting and scalar curvature detecting.

The proof uses the orientation identity only for the presentation group $G$ and the
fundamental list chosen in the construction. The scalar side does not use it.

## Dependencies

Lean `v4.36.0`, with revisions locked in `lake-manifest.json`:

- [TauCeti](https://github.com/TauCetiProject/TauCeti) (tag `v4.36.0`): de Rham cohomology,
  differential forms, degree theory, Lie groups, scalar curvature.
- [Mathlib](https://github.com/leanprover-community/mathlib4) (through TauCeti).

## Development

**Do not start with `lake build` or by opening files in VS Code.** Without the caches, Lake
compiles Mathlib and TauCeti from source, which takes a long time. Follow these three steps in order.

**1. Register the TauCeti cache (once per machine).** TauCeti publishes its compiled files in
its own public cache (see [taucetiproject.org](https://taucetiproject.org)). Add these lines
to `~/.lake/config.toml` (or the file named by `LAKE_CONFIG`):

```toml
[[cache.service]]
name = "tauceti"
kind = "s3"
artifactEndpoint = "https://cache.taucetiproject.org/artifacts"
revisionEndpoint = "https://cache.taucetiproject.org/revisions"
```

This does not make the service Lake's default; nothing else changes.

**2. Download the compiled Mathlib and TauCeti.** Run these in the repository root.

```sh
lake exe cache get
lake cache get --service tauceti --repo TauCetiProject/TauCeti --package TauCeti
```

**3. Build.**

```sh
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
- [CharacterClasses](CartanDetection/CharacterClasses.lean): `DegreeDetecting` in real de Rham cohomology (and `FundamentalOrientationIdentity`).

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
4. **Orientation identity** (`fundamentalOrientationIdentity_of_fundamentalData`,
   [OrientationIdentity](CartanDetection/OrientationIdentity.lean)). Run step 3 backwards for the
   trivial presentation of the point by `H` (`G = K = H`, `X = pt`). There the twisted Weyl map
   is the Weyl map `H/T × T → H`, and the detection class is the number `dim W⁰ - dim W¹ ≠ 0`.
   Product formula and Fubini show that the pullback of the product of the odd characters is pure
   of top degree with nonzero integral. Injectivity of the Weyl-map pullback on the algebra
   generated by the odd characters transfers this to `H`. A conjugation moves an arbitrary
   torus and chamber to the ambient ones.
5. **Scalar detection** (`constructed_scalarDetecting`). Highest-weight reduction bounds the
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
| Orientation identity | [OrientationIdentity](CartanDetection/OrientationIdentity.lean), [PointPresentation](CartanDetection/Lib/PointPresentation.lean), [PointJacobian](CartanDetection/Lib/PointJacobian.lean), [PointConstruction](CartanDetection/Lib/PointConstruction.lean), [PointClasses](CartanDetection/Lib/PointClasses.lean), [PointTransport](CartanDetection/Lib/PointTransport.lean), [ProductFubini](CartanDetection/Lib/ProductFubini.lean), [BiInvariant](CartanDetection/Lib/BiInvariant.lean), [OrientationAssembly](CartanDetection/Lib/OrientationAssembly.lean) | The trivial presentation of the point, its Cartan datum with no odd factors, the torus-class Fubini constant, injectivity of the Weyl-map pullback on bi-invariant classes, and transport of fundamental data to the ambient torus. |
| Scalar side | [Scalar](CartanDetection/Lib/Scalar.lean), [ToralCasimir](CartanDetection/Lib/ToralCasimir.lean), [CasimirTransport](CartanDetection/Lib/CasimirTransport.lean), [SpinCasimir](CartanDetection/Lib/SpinCasimir.lean), [SymmetricCurvature](CartanDetection/Lib/SymmetricCurvature.lean), [SupportBounds](CartanDetection/Lib/SupportBounds.lean), [WeightHull](CartanDetection/Lib/WeightHull.lean), [ScalarConstructed](CartanDetection/Lib/ScalarConstructed.lean) | Highest-weight reduction of the Casimir, the spin Casimir `⅛ ∑ ‖[e_i, e_j]‖²`, `scal = ∑ ‖[e_i, e_j]‖²` via O'Neill, the spin-weight bound, the weight-hull inclusion and `constructed_scalarDetecting`. |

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

## Acknowledgements
This formalization builds on [Lean 4](https://lean-lang.org),
[Mathlib](https://github.com/leanprover-community/mathlib4) and
[TauCeti](https://github.com/TauCetiProject/TauCeti).

*Funding.*
Rudolf Zeidler was funded by
- the Deutsche Forschungsgemeinschaft (DFG, German Research Foundation) – Project number
523079177,
- the European Union (ERC Starting Grant 101116001 – COMSCAL). Views
and opinions expressed are however those of the author(s) only and do not necessarily reflect
those of the European Union or the European Research Council Executive Agency. Neither the
European Union nor the granting authority can be held responsible for them.

## License
Copyright 2026 Rudolf Zeidler. Released under the Apache 2.0 license; see [LICENSE](LICENSE).
