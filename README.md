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
| [Geometry](CartanDetection/Geometry.lean) | [Symmetric presentation](../vault/definitions/symmetric_presentation.md) | A smooth compact simply connected boundaryless Riemannian space with global point symmetries. A presentation records the involution, quotient fibres, and an invariant metric whose horizontal restriction induces the given metric. Existence of such a presentation is admitted. |
| [Datum](CartanDetection/Datum.lean) | [Cartan datum](../vault/definitions/cartan_datum.md), [metric Casimir](../vault/definitions/metric_casimir.md) | Smooth unitary actions on abstract finite-dimensional complex inner product spaces. The full action uses the orthogonal sum of the graded pieces and the ordered tensor of the nonzero factors; its Casimir is the negative sum of squared infinitesimal operators. Constructing the **isotropy** spin cover and choosing the metric-orthonormal Lie basis remain open. `ScalarDetecting` uses `ContinuousLinearMap.IsPositive` and TauCeti's scalar curvature of the Levi-Civita connection at the base point. `metricCasimir_toMatrix` and `scalarDetecting_iff_matrix` give the computational matrix forms. |
| [Cohomology](CartanDetection/Cohomology.lean) | [Detection predicates](../vault/definitions/degree_and_scalar_curvature_detection.md) | [RationalCohomology](CartanDetection/RationalCohomology.lean) lifts TauCeti’s cup, unit and pullback to total degree. [Orientation](CartanDetection/Orientation.lean) constructs the normalized top class via TauCeti’s integral comparison and `evalFundamentalClass`. The odd character is the right slant by the positive circuit on ℝ/ℤ. The clutched bundle’s even character, the finite-cover character, fundamental-representation recognition and Cartan map descent remain open. |
| [Construction](CartanDetection/Construction.lean) | [Definition 3.6](../vault/definitions/constructed_cartan_datum.md) | Single pending construction supplies the compatible torus, list of fundamental representations and datum. Its odd factors are indexed into **that same list**. Filling this hole requires the involution-orbit and graded-coefficient constructions, not either detection result. |
| [Degree](CartanDetection/Degree.lean) | [Conditional Proposition 3.12](../vault/proofs/degree_detection_from_character_orientation_proof.md) | [RightSlant](CartanDetection/RightSlant.lean) uses TauCeti’s `singularSlant` with the factor swap and proves the base-first evaluation law. The torus integral uses the rationalized integral fundamental class of the oriented torus from the construction; its degree shift is proved. Twisted Weyl map descent, flag integration and the three transfer identities remain open. The deduction `degreeDetecting_of_orientation` is written out: derive top-degree purity, apply Euler transfer, and divide by the nonzero rational factors. |
| [Scalar](CartanDetection/Scalar.lean) | [Proposition 3.16](../vault/proofs/constructed_cartan_datum_scalar_detecting_proof.md) | The coefficient-weight inclusion, bound on the **isotropy** spin weight hull and metric highest-weight reduction are separate obligations. Their combination and the joint existence deduction are written out. |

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
