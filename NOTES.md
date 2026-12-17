# Notes for checking the proof

## Scope

The starting point is the usual convex-body reading of “convex surface” in [Auerbach’s Problem 84](https://www.osti.gov/servlets/purl/7218289#page=30). Projective maps between the two section planes need only carry the entire boundary of the first disc onto that of the second. The preimage of the target line at infinity misses that boundary and therefore misses the filled disc. This is why a planar convex body can be used throughout the argument.

The ambient dimension may increase in Theorem 1, but the sections and projections always have dimension two. No conclusion is asserted for projective equivalence of arbitrary higher-dimensional sections.

## Where the proof needs care

1. **Local choices.** A family of sets in a projective orbit need not come with a family of projective maps. In Lemma 3 the differentiations are all in the group variable. The action is on the compact projective plane, so the integrals are defined even when a projectivity sends part of the model through the line at infinity. Pullback is invertible on smooth densities. This makes the rank of the collection of all moment differentials constant.
2. **The regular level set.** Only the rank of a finite selection of differentials can drop. On the regular part of the chosen level the remaining differentials vanish on the tangent space, so all moments are constant on each connected component. Second countability gives at most countably many such images. The normalized discs stay in that regular part because the derivative with respect to the correcting parameters stays invertible. This does not require the initial maps to be bounded.
3. **Transition around the equator.** The change of identifications is a loop acting on a fixed model disc. A change by a single constant automorphism makes the base point of the loop the identity. If the path of a boundary point has degree zero it extends over a disc, giving a nonzero tangent field. A global continuous choice of identifications on the whole sphere would already contradict this obstruction.
4. **From winding to an ellipse.** Translation numbers for the lifted boundary maps interpolate between zero and a nonzero integer. At an irrational value, a fixed point furnished by Brouwer lies in the interior. In those centered coordinates the projective denominator has constant term one and remains positive on the disc. The even part of its gauge is an invariant norm, so both forward and inverse powers of the linear numerator are bounded. Irrational rotation of rays then forces the formula in Lemma 4. The origin chosen here need not agree with the common point of the sections.
5. **Recovering the body.** The linear and quadratic data of the ellipses are recovered from a single function, the gauge for sections and the support function for projections. The odd part and the square of the even part obey identities involving only two vectors at a time. They agree on overlaps without choices of local axes or centers.

## Closely related sources

- [Auerbach, Mazur and Ulam (1935)](https://doi.org/10.1007/BF01733278) concern affine equivalence, as summarized in [Süss’s review](https://zbmath.org/2533474).
- [Klee’s K16 and Grünbaum’s commentary](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=50) discuss a projective question for centrally symmetric bodies with sections through the center. The cited [Auerbach paper of 1940](https://doi.org/10.4064/sm-9-1-17-22) assumes that the automorphism group of a single surface acts transitively on its points. The present argument obtains transitivity on a section boundary and gives its own proof that the section is an ellipse. We make no priority claim concerning the centered case.
- The [Functor Foundation snapshot](https://github.com/Functor-Foundation/scottish-book/blob/3b3f0b51282389a4199d029e2d7769605f7503fe/FormalConjectures/ScottishBook/84.lean) records the projective question and distinguishes it from the affine theorem. Its [audit](https://github.com/Functor-Foundation/scottish-book/blob/3b3f0b51282389a4199d029e2d7769605f7503fe/audit/audit.md) records no proof of the main statement.
- The [K16 benchmark file](https://github.com/maxvonhippel/budden-bench/blob/66a10282fec151c6ca447e28cebf050e5a815fb8/problems/klee/problem_K-16/formalization.lean) uses affine equivalence in its simplified projective definition and leaves the statement with a proof placeholder.

These checks are a record of the sources examined. They cannot establish that no previous proof exists.
