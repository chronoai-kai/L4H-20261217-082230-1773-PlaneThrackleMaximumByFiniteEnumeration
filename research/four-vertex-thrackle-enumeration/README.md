# Four vertices in the plane thrackle enumeration

Lean checks a four-edge drawing on four vertices and a rotation certificate with the same endpoints. The vertices are $(0,0),(1,0),(0,1),(1,1)$ and the edges join the pairs $01,02,03,12$. The segments for $03$ and $12$ cross at $(1/2,1/2)$. Every other pair meets at its common endpoint. [Drawing](FourVertexDrawing.lean) · [Rotation certificate](FourVertexCertificate.lean)

The independent finite search covers all simple endpoint graphs on four vertices. For any edge there is at most one disjoint edge. Intersecting paths for incident edges already share their endpoint, and the paths for a disjoint pair must share one interior label. It follows that each path has at most one shared interior label. Every other interior label has degree two. Suppressing a private subdivision vertex decreases the vertex and edge counts by one, and a face walk simply follows both incident segments in succession. Thus this suppression preserves the Euler test. After suppression, ordering the private labels anywhere along a path has the same effect when the fixed-length segments are restored. Relabeling these vertices and reindexing the rows also preserve the face count. This reduction allows one representative path labeling per endpoint graph.

For each representative the script visits every cyclic order at each label, up to the choice of the first dart. At a shared interior label it visits only the two alternating orders. This gives 96 rotation systems on the six five-edge graphs and 128 on the six-edge graph, with zero Euler matches in either group. At four edges it finds 24 matches across 12 of the 15 endpoint graphs. Run **python3 enumerate_four.py** to reproduce the search and the Lean rotation data. The reduced search gives a maximum of four within the representative systems. The subdivision and relabeling argument identifies the step needed to transfer the upper bound to every frozen certificate. [Search and generator](enumerate_four.py) · [Observed output](enumerate-four.log)

Lean 4.35.0 checked the explicit drawing and rotation certificate against the frozen target with --trust=0. The declarations use propext, Classical.choice and Quot.sound. A second implementation enumerates the reduced rotation systems in Lean. Kernel reduction checks 24 Euler matches among 60 four-edge systems, zero among 96 five-edge systems, and zero among 128 six-edge systems. Those declarations use only propext. The reduction from the frozen certificate to these systems and the general correspondence between smooth drawings and planar rotations remain to be formalized. [Lean enumeration](ReducedFourVertex.lean) [Frozen target](https://github.com/lean4human/L4H-20261217-082230-1773-PlaneThrackleMaximumByFiniteEnumeration/blob/e302ef73958da6fa7abd62e11ebefe241a5d559f/lean/targets/proposition/Target.lean) · [Crossing-order method](https://arxiv.org/pdf/1002.3904)

## Closed boundary walks give the frozen face orbits

A nonempty closed walk follows the face map around its listed darts,
returning to the initial dart after the last one. Every listed dart
occurs during one traversal. Every later iterate stays in the list.
Lean checks that the finite orbit therefore equals the set of listed
darts as soon as the cutoff covers one traversal. A one-dart face is
included.

A walk with distinct darts has length at most $2m(m+1)$, the number
of darts in the frozen encoding. This is within the cutoff in orbit30.
The new result connects the boundary lists in the band argument to
the actual finite orbit set. A full count for all split and merge
steps and the geometric realization remain open in Lean. [Band argument and walk definition](https://github.com/lean4human/L4H-20261217-082230-1773-PlaneThrackleMaximumByFiniteEnumeration/issues/3#issuecomment-7877731888)

Compile the frozen Target.lean before checking BoundaryOrbit.lean in
the pinned environment. Lean 4.35.0 passed at trust level zero with
warnings treated as errors. The original additions are shared under
CC BY 4.0.

## Face count of the reduced fan

The fan construction has one spoke per station on a vertical segment. After suppressing private degree-two vertices and removing the pendant spoke tails, its rotation has one triangular face per vertical edge and one outer face. [Fan construction and its finite checks](https://github.com/lean4human/L4H-20261217-082230-1773-PlaneThrackleMaximumByFiniteEnumeration/issues/3#issuecomment-7831786347)

`FanBoundary.lean` checks the reduced face successor. Its face code is constant along the successor, visits every dart in the identified face within the finite cutoff, and takes exactly one value for each triangle and the outer face. With five stations, the four triangular cycles have length three and the outer cycle has length six. Run `lean --trust=0 -DwarningAsError=true FanBoundary.lean` with the pinned Mathlib environment. The link from the full padded certificate to this reduced rotation still needs a Lean proof.
