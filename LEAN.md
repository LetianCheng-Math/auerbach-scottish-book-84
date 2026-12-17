# Lean proof of Scottish Book Problem 84

[`Auerbach.scottish_book_84_ambient`](Auerbach/Ambient.lean) proves that the boundary of a compact convex set in Euclidean three-space is an affine image of the unit sphere when the sections of the boundary through one interior point are pairwise projectively equivalent.

For each pair of two-dimensional subspaces `P` and `Q`, intersect the boundary with the affine planes `o + P` and `o + Q`. The hypothesis asks for an invertible real 4 × 4 matrix carrying the projective points of the first intersection onto those of the second, with `x` represented by `[x : 1]`. The matrix can depend on the pair. There is no hypothesis that it fixes `o` or varies continuously.

## Main declarations

All names below are in the `Auerbach` namespace.

- [`sectionsOfAmbient`](Auerbach/Ambient.lean) restricts the ambient projectivity to an invertible projectivity between the planes. The homogeneous boundary rays span the homogeneous plane.
- [`scottish_book_84` and `ellipsoidOfProjectiveSections`](Auerbach/ScottishBook.lean) use real-linear plane coordinates on ℂ and real 3 × 3 homogeneous matrices. Only the section boundaries occur in the equivalence hypothesis. [`equivalentSectionsOfPlanes` and `ballSections`](Auerbach/Coordinates.lean) prove that one choice of coordinates per pair suffices and that the unit ball satisfies the hypothesis.
- [`ellipsoidOfProjectiveProjections`](Auerbach/Orthogonal.lean) assumes pairwise projective equivalence of the **filled orthogonal projections** onto two-planes. Both general theorems apply in every finite dimension at least three. Their conclusion [`Ellipsoid`](Auerbach/Ellipsoid.lean) gives one affine equivalence taking the closed unit ball to the body and its sphere to the boundary.

## How the proof works

The formalization uses homogeneous cones for the local choice of projectivities. This lets the moment argument work with a linear group. The explicit frame change at the equator supplies the winding obstruction used in the paper.

| Step | Files |
| --- | --- |
| Choose the sign of a homogeneous matrix and recover the positive cone from its boundary rays. | [Cone](Auerbach/Cone.lean) · [Homogeneous](Auerbach/Homogeneous.lean) · [Boundary](Auerbach/Boundary.lean) |
| Differentiate compactly supported test integrals on moving sets, including unbounded cones. | [MovingIntegral](Auerbach/MovingIntegral.lean) · [Moments](Auerbach/Moments.lean) |
| Select finitely many independent differentials. On their regular level each further observable takes at most countably many values. Continuous normalization makes the observables locally constant. Smooth tests separate the resulting convex sets. | [Regular](Auerbach/Regular.lean) · [Rank](Auerbach/Rank.lean) · [Parameters](Auerbach/Parameters.lean) · [Normalize](Auerbach/Normalize.lean) · [LocalLift](Auerbach/LocalLift.lean) |
| Construct the local charts, prove compatibility and compute the frame change. For projections, prove continuity of the gauge under varying surjective linear maps. | [Actions](Auerbach/Actions.lean) · [Family](Auerbach/Family.lean) · [Planes](Auerbach/Planes.lean) · [ImageGauge](Auerbach/ImageGauge.lean) · [Shadows](Auerbach/Shadows.lean) |
| Patch the charts on each hemisphere. The frame change winds twice, forcing a nonzero winding on the model boundary. | [Patching](Auerbach/Patching.lean) · [Hemisphere](Auerbach/Hemisphere.lean) · [Atlas](Auerbach/Atlas.lean) · [Equator](Auerbach/Equator.lean) |
| Obtain a symmetry without periodic boundary points, find an interior fixed point and derive the conic equation. | [Lift](Auerbach/Lift.lean) · [Rotation](Auerbach/Rotation.lean) · [Disc](Auerbach/Disc.lean) · [Projective](Auerbach/Projective.lean) · [Gauge](Auerbach/Gauge.lean) · [Plane](Auerbach/Plane.lean) · [Rigidity](Auerbach/Rigidity.lean) · [Conic](Auerbach/Conic.lean) · [Loop](Auerbach/Loop.lean) |
| Recover the body from elliptic sections using the gauge, or from elliptic projections using the support function. | [Sections](Auerbach/Sections.lean) · [Ellipsoid](Auerbach/Ellipsoid.lean) · [Support](Auerbach/Support.lean) · [Projections](Auerbach/Projections.lean) |

## Reproduce the checks

With Elan installed, run these commands from the repository root. The [toolchain](lean-toolchain) and [mathlib revision](lakefile.toml) are pinned.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the key definitions, the four principal statements and the axioms of 30 results. All 30 use only `propext`, `Classical.choice` and `Quot.sound`.

## Check the original statement

After building, run the optional [statement check](check_statement.py) with Python 3.

```sh
python3 check_statement.py
```

The script retrieves the [original declaration](https://github.com/Functor-Foundation/scottish-book/blob/3b3f0b51282389a4199d029e2d7769605f7503fe/FormalConjectures/ScottishBook/84.lean) and the [affine chart and projective equivalence definitions](https://github.com/Functor-Foundation/scottish-book/blob/3b3f0b51282389a4199d029e2d7769605f7503fe/FormalConjecturesForMathlib/LinearAlgebra/Projectivization/AffineChart.lean) at a fixed revision of the Functor Foundation repository. It verifies both SHA-256 hashes. To use a local checkout of that revision, pass its root directory as the sole argument.

The script imports `Auerbach.Ambient` in a temporary Lean file, retains the upstream definitions and theorem type, and supplies `Auerbach.scottish_book_84_ambient` directly as the proof term. It omits the upstream category annotations and unrelated declarations. This tests type compatibility in this project's toolchain. It does not build or modify the upstream repository.

```text
'ScottishBook84.scottish_book_84' depends on axioms: [propext, Classical.choice, Quot.sound]
```
