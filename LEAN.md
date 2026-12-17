# Lean verification

The paper proposes a proof of Scottish Book Problem 84. The Lean development proves the reduction to local charts, along with several independent lemmas. **The original problem is only partially formalized.**

## What the main theorems say

Both results use a finite-dimensional real inner product space. The conclusion [`Ellipsoid K`](Auerbach/Ellipsoid.lean) gives a single affine equivalence carrying the closed unit ball onto `K` and the unit sphere onto its frontier.

- [`ellipsoidOfLocalCharts`](Auerbach/Atlas.lean) takes a compact convex body, an interior point, a model disc with an atlas, and projective maps from each section boundary to the model boundary. It allows the marked point to move.
- [`projectionsOfLocalCharts`](Auerbach/Projections.lean) uses the same model data for the two-dimensional orthogonal projections. Each projection can have its own marked interior point.

The dimension bound in both statements is two. In the paper, dimension at least three is used to produce the atlas. The Lean statements take that atlas as an input.

## Remaining geometric input

[`SectionToModel`](Auerbach/Main.lean) records the affine-chart formula for a projectivity. After translating the marked point to zero, the map has the form

```text
x ↦ (M x + b) / (1 + l x).
```

It sends zero into the interior of the model disc and sends the section boundary into its frontier, with nonzero denominator there.

[`Atlas D`](Auerbach/Atlas.lean) specifies sets of allowable maps between boundary circles over the northern and southern hemispheres. They admit local continuous choices with continuous inverses. Changing a choice on the right by a model symmetry preserves admissibility. Along the equator the normalized comparison of any two choices, with the change of oriented tangent frame given by multiplication by the square of the equatorial coordinate, must act by a projective symmetry of the model disc.

To derive the original conjecture in Lean, one still has to construct these inputs from the unmarked projective equivalences. This includes passing to filled discs and continuous families, verifying the smooth moment and rank arguments in Section 2 for the projective group, and realizing the tangent frames and their comparison in the actual family. The paper supplies those arguments in prose.

## Checked results

| Part of the argument | Lean sources |
| --- | --- |
| A regular level has countably many orbit images under the stated path, differential and separation hypotheses. A uniform contraction and this countability criterion yield local charts on a connected neighborhood. These criteria are proved separately. | [Selection](Auerbach/Selection.lean) |
| Glue local charts on a square, pass to a disc by retraction, then assemble a based transition loop. | [Patching](Auerbach/Patching.lean) · [Hemisphere](Auerbach/Hemisphere.lean) · [Atlas](Auerbach/Atlas.lean) |
| A closed lift of the boundary orbit would contradict the two turns of the frame change. | [Equator](Auerbach/Equator.lean) |
| Lift the family, prove continuity of translation number and obtain a symmetry without periodic boundary points. | [Lift](Auerbach/Lift.lean) · [Rotation](Auerbach/Rotation.lean) |
| Prove the planar fixed point theorem by lifting the displacement angle, recenter a projectivity, and derive its gauge identity. | [Disc](Auerbach/Disc.lean) · [Projective](Auerbach/Projective.lean) · [Gauge](Auerbach/Gauge.lean) |
| Prove the rotation normal form, density and gauge formula. Derive the conic equation and the ellipse conclusion of Lemma 4. | [Plane](Auerbach/Plane.lean) · [Rigidity](Auerbach/Rigidity.lean) · [Conic](Auerbach/Conic.lean) · [Loop](Auerbach/Loop.lean) |
| Pull back conic equations, glue their quadratic and linear parts, and construct the affine equivalence. | [Main](Auerbach/Main.lean) · [Sections](Auerbach/Sections.lean) · [Ellipsoid](Auerbach/Ellipsoid.lean) |
| Determine compact convex bodies by their support functions and deduce the projection theorem. | [Support](Auerbach/Support.lean) · [Projections](Auerbach/Projections.lean) |

## Reproduce the checks

With Elan installed, run the following from the repository root. The [toolchain](lean-toolchain) and [mathlib revision](lakefile.toml) are pinned.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the key definitions and theorem statements, then queries the axioms of 14 results. All 14 use only `propext`, `Classical.choice` and `Quot.sound`. The chart hypotheses are visible in the theorem statements and must be checked separately from the axiom lists.
