# Oda4D: Lattice Addition for Smooth 4-Polytopes with a Common Normal Fan

[中文说明](README_CN.md)

Complete, zero-`sorry` Lean 4 formalization of the common-fan Oda conjecture in dimension four (Lean `4.36.0` / Mathlib `v4.36.0`), built on top of [`CommonFan`](https://github.com/LearnChtholly/oda-smooth-3d-lean) (which supplies the arbitrary-dimension weighted zonotope / local box-averaging criterion and the 3-dimensional base case).

## Main Formalized Theorems

All declarations live in namespace `Oda4D` (entrypoint [Oda4D.lean](Oda4D.lean)):

- **Common-fan lattice addition in dimension 4** ([Oda4D/Main.lean](Oda4D/Main.lean)):
  - `Oda4D.oda_4d_common_fan`: For any full-dimensional smooth lattice 4-polytopes $P, Q \subset \mathbb{R}^4$ with the same smooth normal fan $F$ and any $z \in (P + Q) \cap \mathbb{Z}^4$, there exist $p \in P \cap \mathbb{Z}^4$ and $q \in Q \cap \mathbb{Z}^4$ with $p + q = z$.
  - `Oda4D.oda_4d_common_fan_set_eq`: Literal Minkowski-sum set equality in $\mathbb{R}^4$,
    $$((P + Q) \cap \mathbb{Z}^4) = (P \cap \mathbb{Z}^4) + (Q \cap \mathbb{Z}^4),$$
    together with the pointwise identities `SmoothPolytopeD.add_toSet_eq` (`(P.add Q).toSet = P.toSet + Q.toSet`) and `SmoothPolytopeD.smul_toSet_eq` (`(P.smul m hm).toSet = (m : ℝ) • P.toSet`).
- **Integer Decomposition Property (IDP) & finite families in dimension 4** ([Oda4D/Main.lean](Oda4D/Main.lean)):
  - `Oda4D.smooth_4d_idp` and `Oda4D.smooth_4d_idp_dilate`: Every full-dimensional smooth lattice 4-polytope $P$ has the integer decomposition property: for every integer $m \ge 1$, every lattice point of $mP$ is a sum of $m$ lattice points of $P$.
  - `Oda4D.oda_4d_common_fan_list`: Lattice addition holds for any nonempty finite family of smooth 4-polytopes sharing a common normal fan.

## Building and Verification

On a fresh checkout (requires `elan` / Lean `4.36.0`):

```bash
lake exe cache get
lake build Oda4D
lake env lean Verify4D.lean
```

- **Axiom audit** ([Verify4D.lean](Verify4D.lean), recorded output in [Axioms.txt](Axioms.txt)): `#print axioms` on all 22 core theorems reports strictly `[propext, Classical.choice, Quot.sound]`, with zero `sorry`s, zero custom axioms, and zero `native_decide` / `unsafe` constructs.
- **Non-vacuity check** ([Verify4D.lean](Verify4D.lean)): Explicitly constructs the standard 4-simplex $\Delta_4$ (`fanDelta4 : SmoothFanD 4`, `unitSimplex4 : SmoothPolytopeD fanDelta4`) and instantiates `oda_4d_common_fan` and `smooth_4d_idp` on it.

## Module Overview

| Module | Contents |
|---|---|
| [Oda4D/Defs.lean](Oda4D/Defs.lean) | Dimension-generic `SmoothFanD d`, `SmoothPolytopeD F`, $2^d$-corner containment, and the chart box criterion via `CommonFan.weighted_local_criterion` |
| [Oda4D/Combinatorics.lean](Oda4D/Combinatorics.lean) | Disjoint crossing pairs lemma (`disjoint_crossing_pairs`), greedy integer and block allocations |
| [Oda4D/Geometry.lean](Oda4D/Geometry.lean) | Transfer test, smooth turning bound, simplex lift fee, unified smallest missing corner ($k \ge 2$), and slice lifting |
| [Oda4D/LinkFan4D.lean](Oda4D/LinkFan4D.lean) | 3D link-fan descent to `CommonFan.oda_equal_smooth_normal_fan`, boundary / depth-0, two-level slab, and two-plane splittings |
| [Oda4D/BoxTemplates.lean](Oda4D/BoxTemplates.lean) | All 29 unimodular 4D local box templates ($|\det| = 1$), exact costs, and 16-corner verification wrappers |
| [Oda4D/Criteria.lean](Oda4D/Criteria.lean) | Descending simplices, one-step terminal facets, several-height criterion, two-layer group criterion, two-prescribed-masses lemma, and terminal marked-tetrahedron lemma |
| [Oda4D/Planar.lean](Oda4D/Planar.lean) | Planar addition lemma for optional stellar subdivisions of a smooth 2D fan |
| [Oda4D/MiddleCone.lean](Oda4D/MiddleCone.lean) | Middle section between parallel end facets, arbitrary-dimension narrow simplex middle-slice splitting, and missing middle-corner splitting |
| [Oda4D/Slices.lean](Oda4D/Slices.lean) | Bundle-simplex splitting, first-strip description, small-maximum prism, and smooth two-face rectangle lemmas |
| [Oda4D/Narrow.lean](Oda4D/Narrow.lean) | Facet identity and narrow sum-two / width-two codimension-$\ge 2$ projection splittings |
| [Oda4D/Unmarked.lean](Oda4D/Unmarked.lean) | Vertices incident to no marked triangle ($[0,1]^4$, $2\Delta_3$ facet, triangular prism, middle section) |
| [Oda4D/Tetrahedron.lean](Oda4D/Tetrahedron.lean) | Target depth $\ge 5$ and all marked-tetrahedron local placements (including active triples and the exceptional tetrahedron) |
| [Oda4D/Complementary.lean](Oda4D/Complementary.lean) | Marked-triangle target depth $\ge 5$ and two complementary marked triangles |
| [Oda4D/SingleMarkPos.lean](Oda4D/SingleMarkPos.lean) | Receiver / collapse-capacity / matching-receiver lemmas and one marked triangle with two positive slopes (including unified double-contraction box) |
| [Oda4D/SingleMarkZero.lean](Oda4D/SingleMarkZero.lean) | One marked triangle with one zero slope (one, two, or zero shared labels and collapsed singletons) |
| [Oda4D/Main.lean](Oda4D/Main.lean) | Incidence assembly, `oda_4d_common_fan`, `oda_4d_common_fan_set_eq`, `oda_4d_common_fan_list`, `smooth_4d_idp`, `smooth_4d_idp_dilate`, `add_toSet_eq`, `smul_toSet_eq` |
| [Verify4D.lean](Verify4D.lean) | Axiom audit (`#print axioms`) and concrete $\Delta_4$ non-vacuity witness |
