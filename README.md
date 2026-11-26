# Conditional Cartan detection (Lean 4.36.0)

The target is `CartanDetection.exists_detecting_cartan_datum` in
[`CartanDetection/Target.lean`](CartanDetection/Target.lean), following the vault's
[conditional Theorem 3.1](../vault/statements/detecting_cartan_data_from_character_orientation.md):

```lean
theorem exists_detecting_cartan_datum (h : OrientationInput) (X : SymmetricSpace) :
    ∃ (P : Presentation X) (D : CartanDatum P), DegreeDetecting D ∧ ScalarDetecting D
```

`h` is the [orientation identity](../vault/definitions/fundamental_character_orientation_identity.md)
on **G**, for its ordered fundamental representations. The equality is in total rational
cohomology, not only after projection to top degree. It is a theorem argument, not an axiom,
not assumed degree detection on **X**, and not needed on the scalar side. The theorem does not
assert or prove this input. There are no Dirac operators, indices, comparison maps, or K-groups
in the target or its proof route.

## Build

```sh
cd lean
lake exe cache get  # mathlib binary cache, optional but recommended on a fresh checkout
lake build
```

With elan installed, `lean-toolchain` selects **Lean v4.36.0**. `lake-manifest.json` locks
TauCeti and its matching mathlib revision; there are no machine-local dependency paths.
`lake build` elaborates the target **with intentional `sorry` warnings**. It does not prove
Theorem 3.1. To list outstanding declarations, run `rg -n '\bsorry\b' CartanDetection/`.

## Where to work

| File | Vault counterpart | What is implemented / what remains |
|---|---|---|
| [Geometry](CartanDetection/Geometry.lean) | [Symmetric presentation](../vault/definitions/symmetric_presentation.md) | [SmoothReflection](CartanDetection/SmoothReflection.lean) proves joint smoothness of the point symmetries. [IsometryAtlas](CartanDetection/IsometryAtlas.lean) constructs the transitive compact isometry component as a Lie group, using orbit sections and closed matrix stabilizers. [LiftedPair](CartanDetection/LiftedPair.lean) constructs its simply connected covering Lie group, lifted smooth involution and surjective orbit map with surjective differential. [LiftedCartan](CartanDetection/LiftedCartan.lean) identifies the kernel of the orbit differential and its restriction to the negative eigenspace. [ReflectionPoles](CartanDetection/ReflectionPoles.lean) shows that the stabilizer, the identity component of the fixed subgroup, has finite index there. [OrbitMetric](CartanDetection/OrbitMetric.lean) constructs an invariant reference metric. [LiftedCompact](CartanDetection/LiftedCompact.lean) proves compactness upstairs: the covering kernel is finitely generated abelian, [DeckPeriod](CartanDetection/DeckPeriod.lean) extends its real periods by Haar averaging, and [RealPeriods](CartanDetection/RealPeriods.lean) shows all extended characters vanish. [NormalizedRoots](CartanDetection/NormalizedRoots.lean) constructs the ordinary crystallographic roots on the maximal torus containing the flat, normalized by 2π. [CorootPeriods](CartanDetection/CorootPeriods.lean) proves the simply connected period inclusion by integrating the fundamental highest-weight modules: the determinant-one commutant is finite by Schur, so the intertwiner group covers G. For [Helgason VII.8.2](../vault/proofs/helgason_involution_fixed_group_connected_proof.md), [OrdinaryWallImages](CartanDetection/OrdinaryWallImages.lean) proves chartwise thinness of each nonconstant affine root wall's polar image: the doubled exponential has a common larger angular stabilizer and the radial hyperplane loses one further dimension. [FixedConnected](CartanDetection/FixedConnected.lean) proves full fixed-group connectedness unconditionally: the negative centralizer recovers the flat off the walls, the torus centralizer is open in its normalizer, and invariance of domain turns local polar injectivity into local invertibility. [LiftedFixed](CartanDetection/LiftedFixed.lean) identifies the full fixed subgroup with the lifted stabilizer. [LiftedPresentation](CartanDetection/LiftedPresentation.lean) still needs an invariant metric agreeing with the specified one on the negative eigenspace. |
| [Datum](CartanDetection/Datum.lean) | [Cartan datum](../vault/definitions/cartan_datum.md), [metric Casimir](../vault/definitions/metric_casimir.md) | Smooth unitary actions on abstract finite-dimensional complex inner product spaces. The full action uses the orthogonal sum of the graded pieces and the ordered tensor of the nonzero factors; its Casimir is the negative sum of squared infinitesimal operators. [Isotropy](CartanDetection/Isotropy.lean) proves connectedness of the fixed subgroup via the projection fibration. [IsotropyAction](CartanDetection/IsotropyAction.lean) constructs its special orthogonal action on 𝔭. [SpinCover](CartanDetection/SpinCover.lean) pulls back the double cover of this orthogonal action, using the two-element group in rank zero. [CoverDifferential](CartanDetection/CoverDifferential.lean) uses the constant-rank theorem to prove that the cover differential is injective. The metric basis is obtained by normalizing an orthogonal basis of the pulled-back form. `ScalarDetecting` uses `ContinuousLinearMap.IsPositive` and TauCeti's scalar curvature of the Levi-Civita connection at the base point. `metricCasimir_toMatrix` and `scalarDetecting_iff_matrix` give the computational matrix forms. |
| [Cohomology](CartanDetection/Cohomology.lean) | [Detection predicates](../vault/definitions/degree_and_scalar_curvature_detection.md) | [RationalCohomology](CartanDetection/RationalCohomology.lean) lifts TauCeti’s cup, unit and pullback to total degree. [Orientation](CartanDetection/Orientation.lean) constructs the normalized top class via TauCeti’s integral comparison and `evalFundamentalClass`. The odd character is the right slant by the positive circuit on ℝ/ℤ. [Roots](CartanDetection/Roots.lean) defines fundamental lists by irreducibility and the highest-weight pairings with the ordered simple coroots. The Cartan map descends continuously along the compact-to-Hausdorff quotient. [Clutching](CartanDetection/Clutching.lean) builds the mapping-torus bundle by changes of time lift. [ChernCharacter](CartanDetection/ChernCharacter.lean) extracts rational Chern classes by twisting with degree-one lines on auxiliary two-tori, slanting the Euler class, and applying Newton’s identities. [CoverCharacter](CartanDetection/CoverCharacter.lean) descends the tensor square of each central-sign piece and takes its rational graded square root with the prescribed rank. |
| [Construction](CartanDetection/Construction.lean) | [Definition 3.6](../vault/definitions/constructed_cartan_datum.md) | [IsotropyTorus](CartanDetection/IsotropyTorus.lean) chooses a maximal torus of the fixed group, embeds it in G, and constructs circle coordinates and a regular chamber point. Still pending: the compatible fundamental representations, their involution orbits, and the graded coefficients. The odd factors are indexed into **that same list**, with one Jacobian column per orbit representative. |
| [Degree](CartanDetection/Degree.lean) | [Conditional Proposition 3.12](../vault/proofs/degree_detection_from_character_orientation_proof.md) | [RightSlant](CartanDetection/RightSlant.lean) uses TauCeti’s `singularSlant` with the factor swap and proves the base-first evaluation law. [TorusCircuit](CartanDetection/TorusCircuit.lean) constructs the torus cycle as the ordered cross product of positive circuits, starting at the point in rank zero. Its slant has the required degree shift. The flag projection descends through the torus quotient. [WeylBlock](CartanDetection/WeylBlock.lean) proves that the transverse determinant is nonnegative and somewhere positive; [WeylRegular](CartanDetection/WeylRegular.lean) uses this to exhibit a regular point of the smooth twisted Weyl map. [WeylValue](CartanDetection/WeylValue.lean) then applies the local inverse and Sard's theorem to find a nonempty finite regular fibre. [CharacterJacobian](CartanDetection/CharacterJacobian.lean) evaluates the restricted-character derivatives by circle slant along ordinary conjugation of each cocharacter and forms their signed determinant. [FlagManifold](CartanDetection/FlagManifold.lean) constructs the flag manifold and its fundamental class. [Gysin](CartanDetection/Gysin.lean) implements flag integration by pulling back the diagonal Thom class and slanting against the flag cycle. `flagIntegral_top` proves that a top-degree input goes to a rational multiple of the orientation; it does not show that this multiple is a nonzero integer for the twisted Weyl integral. That degree identity, the odd-character identity, and Euler transfer remain open. The deduction `degreeDetecting_of_orientation` is written out: derive top-degree purity, apply Euler transfer, and divide by the nonzero rational factors. |
| [Scalar](CartanDetection/Scalar.lean) | [Proposition 3.16](../vault/proofs/constructed_cartan_datum_scalar_detecting_proof.md) | Full weights are simultaneous infinitesimal eigenweights, **isotropy** spin weights are the signed half-sums of rotation speeds on 𝔭, and the Weyl vector is a finite half-sum over positive roots of 𝔨. Convexity extends the spin-weight estimate to the hull. The coefficient-weight inclusion, estimate on the spin weights themselves and metric highest-weight reduction remain open. Their combination and the joint existence deduction are written out. |

**Conventions.** `Total Y` is the direct sum of TauCeti's homogeneous cohomology groups. The
ordered cup product includes the empty product. A nonzero rational multiple absorbs changes
of orientation or factor-order sign; it does not permit changing the representations.
The chosen orientation class pairs to one with the integral fundamental class
(`eval_normalizedTopClass`), including in dimension zero. Manifold models and representation
carriers have no chosen coordinates. Cohomological dimensions are `Module.finrank`; infinitesimal
weights belong to the real dual of `torusLie P`, paired using the restricted presentation metric.
The Lie algebra basis in the Casimir contraction is auxiliary, not a field of the presentation.
In the transfer lemmas we retain nonvanishing rather than the exact signed factor `±2^q`
and Weyl-group order, since that is all the conditional deduction consumes.
