# Auerbach’s plane sections problem

[Four-page paper](output/pdf/paper.pdf) · [LaTeX source](paper.tex) · [Proof notes](NOTES.md) · [Lean guide](LEAN.md)

**Scottish Book, Problem 84.** Suppose a convex body in three-dimensional space is cut by every plane through one interior point. If any two resulting section boundaries can be mapped onto one another by a projective transformation, must the body be an ellipsoid?

This research draft proposes an affirmative answer. The projectivities may move the distinguished point. The proof needs no central symmetry, strict convexity or boundary regularity. It also works for two-dimensional sections in all ambient dimensions at least three, and gives a separate theorem for planar orthogonal projections.

## Proof idea

Local projective identifications are obtained by fixing finitely many integrals of smooth test functions over the sections. We choose identifications on two hemispheres of the sphere of oriented planes. If their transition along the equator could move a boundary point around a loop of winding zero, the sphere would admit a nowhere-zero tangent field.

The resulting nonzero winding yields an automorphism with irrational boundary rotation number. After moving an interior fixed point to the origin, the gauge of the section can differ from a Euclidean norm in suitable coordinates only by a linear form. Its unit disc is therefore an ellipse.

## Lean 4

The [loop lemma](Auerbach/Loop.lean) and the deductions from [elliptic sections](Auerbach/Ellipsoid.lean) and [elliptic projections](Auerbach/Projections.lean) are formalized. The two main Lean results assume compatible local projective charts for a model disc. Constructing those charts from pairwise projective equivalence remains open in the formalization. The [Lean guide](LEAN.md) lists the exact inputs and build commands.

## Historical sources and status

- [Ulam’s transcription, Problem 84, printed page 24](https://www.osti.gov/servlets/purl/7218289#page=30) gives the question. The entry is undated. [Roman Duda’s history, p. 57](https://www.ams.org/bookstore/pspdf/hmath-40-prev.pdf#page=16) places the first 110 problems in 1935.
- [Zawalski, §2.3](https://arxiv.org/pdf/2603.29130#page=5) discusses Auerbach’s question in the context of supporting cones.
- The paper uses no unproved mathematical conjectures. No claim of priority is made.

## Rebuilding

Compile `paper.tex` twice with pdfLaTeX for the typeset text. For the version with page footers and link checks, run `python build.py` with pdfLaTeX, pdftoppm, ReportLab, pypdf, PyMuPDF and Pillow installed. The script writes `output/pdf/paper.pdf`. Its checks concern document layout and navigation.
