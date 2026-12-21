# Classification of covariogram ambiguities in dimension six

**21 December 2026.** [Matheron.classification_six](paperlib/ClassificationSix.lean#L12) proves [Corollary 59](covariogram-dimension.tex#L4253) in both directions. Its only hypotheses are that each set is a convex body in real Euclidean six-space. The proof uses an alternative route through planar factorization. The Lean result does not certify every intermediate assertion in the manuscript. A [short edition](../output/pdf/covariogram-classification.pdf#page=105) keeps the statement and proof, a [one-page account of the formal argument](../output/pdf/covariogram-classification.pdf#page=106) and the [independent-contact estimate](../output/pdf/covariogram-classification.pdf#page=107). Result numbers agree with the [extended manuscript](../output/pdf/covariogram-dimension.pdf#page=134).

## The statement and its two original proof obligations

Let $K,L$ be compact convex bodies with interior in $\mathbb R^6$. Then $g_K=g_L$ and inequivalence under translations and point reflection hold exactly when a common linear change of coordinates and independent translations give $C\times D$ and either $C\times(-D)$ or $(-C)\times D$. Both factors lack a centre of symmetry. Their dimensions are $2+4$ or $3+3$. [SixProducts](paperlib/SelectedSix.lean#L29) states this conclusion and `SixProducts.ambiguity` proves sufficiency.

| Original input to the [reduction](paperlib/MinimumFrontier.lean#L30) | Status | Lean statement |
| --- | --- | --- |
| `rays` | **Discharged for both orientations.** The proof uses the rank and asymmetry of each quotient. | [direction_tests_of_overlap](paperlib/RayFrontier.lean#L19) takes the two bodies and `PlaneOverlap`. No geometric implication enters here. |
| `geometry` | **Discharged.** The finite-ray theorem forces parallelograms for every pair of nonpoint sections. All three possibilities in the four-vertex reduction lead to a contradiction. | [The reduction](paperlib/RayFrontier.lean#L34), [four_pairs_of_finite_axes](paperlib/FlatSections.lean#L136), [polygon_ray_test](paperlib/PolygonRaysComplete.lean#L52). |

For $K=P+Q$ and $L=P-Q$, the test for the factor attached to $Q$ uses the projection of $P$ along the directions of $Q$. For the other factor, exchange the summands and replace $L$ by $-L$. [The one-sided theorem](paperlib/PositiveLimits.lean#L135) only needs $K,L$ to be bodies with this split, $P$ compact and convex, $Q$ of rank four and the quotient of $K$ along the directions of $Q$ asymmetric. It assumes no smoothness, finite energy or doubling bound.

The [expanded statement](paperlib/SixAudit.lean#L11) is checked separately. It spells out the pointwise volume equality, the two trivial equivalences and the full product conclusion using Mathlib types. The same linear isomorphism applies to both bodies, the translations are independent, and both factors must lack a centre in their own ambient spaces. No orthogonality or smoothness is assumed.

## Why the reduction to polygons closes the proof

Let $S$ be a centrally symmetric convex polygon centred at zero with nonempty interior, other than a parallelogram. For every translate of $S$ and every factorization of its Laplace transform into two entire functions on the complex dual, prescribe two lines through zero in the real direction plane. [FiniteRayFactor](paperlib/FlatSections.lean#L23) asks for a real direction outside both lines along which one factor has only finitely many complex zeros. The factor may depend on the direction.

Choose the section grid once. The proof uses the following three steps.

1. Decompose [one point of the body](paperlib/RayFrontier.lean#L44) to fix a pair of origins. Keep both factors, the same growth subsequence, and both section laws on the [resulting grid](paperlib/RayFrontier.lean#L77).
2. For each pair of nonpoint sections, [the entire factors](paperlib/FlatSections.lean#L99) both have infinitely many zeros on every complexified real direction outside two lines. The sum is a full centrally symmetric polygon. [The finite-ray test](paperlib/RayFrontier.lean#L84) thus forces a parallelogram. This step remains valid if a family consists entirely of points, since there is then no nonpoint pair to test.
3. The [four-vertex reduction](paperlib/FourPairReduction.lean#L83) leaves a point family on one side or the other, or, in suitable linear coordinates and up to exchange, a fixed rectangle opposite two distinct coordinate segments. [First variation](paperlib/SupportPoint.lean#L28) and [the point reduction](paperlib/GridReduction.lean#L75) rule out the first two alternatives without excluding individual point sections. [The rectangle exclusion](paperlib/BoxContacts.lean#L137) adds both section tests at each base point and uses [the same exponential tilt](paperlib/BoxPair.lean#L63) for both.

The proof of [polygon_tail](paperlib/PolygonRaysComplete.lean#L42) starts from an arbitrary entire factorization of the untranslated transform. It finds one factor with no zeros sufficiently far along a single positive Fourier ray.

1. [Maximal side](paperlib/MaxSide.lean#L12) chooses a linear chart before inspecting the zero set. The [rescaled area transform](paperlib/EdgeLimit.lean#L53) converges locally uniformly to a product of a sinc function and a sine. [Singular real zeros](paperlib/SingularRoots.lean#L86) obey simultaneous integer congruences at all vertices.
2. In the regular case [joining two crossings](paperlib/JoinTurns.lean) keeps one factor free of zeros on two successive normal disks. A product zero rules out simultaneous freedom of both factors. [Propagation across the gaps](paperlib/NormalTail.lean) gives a zero-free tail.
3. In the exceptional affine hexagon [two-step propagation](paperlib/HexStride.lean) first gives a fixed choice on each parity class. If the choices differ, each sufficiently high even level $2j$ carries one zero of the factor free at odd levels. [The disk count](paperlib/HexDisk.lean) uses the adjacent levels, the gaps and reality of radial zeros. [Reflection](paperlib/MirrorExchange.lean#L66) carries this zero to the next normal in the same factor for odd $j$ and in the opposite factor for even $j$. This [contradicts constancy](paperlib/HexConflict.lean#L76) on the even levels of that second normal. The two parity classes therefore have a common free factor.

[Rotation and translation](paperlib/SphereFactors.lean) yield the required finite-ray test via [polygon_test_of_tails](paperlib/PolygonChord.lean). The rotation includes the opposite direction. Neither individual factor is assumed even. Full irreducibility of the transform, as considered in the separate note on flat sides cited in the extended manuscript, would be stronger than this test.

## How the direction tests are obtained

1. **Unequal opposite sides.** One exposed segment with a point opposite it, or two independent normals with unequal opposite lengths, suffices on that quotient. A shear aligns the midpoints before the real tilt is chosen. The two half-planes use the same tilt and the reflected argument on the second body. [UnequalSides](paperlib/UnequalSides.lean#L31) and [TiltedSide](paperlib/TiltedSide.lean) implement the comparison. With both sides available, `facet_expansions` retains the given factors, the common growth subsequence and every choice of origins.
2. **All polygonal projections in the selected asymmetric setting.** [PolygonProjection.unequal](paperlib/PolygonRays.lean) supplies the two normals. [polygon_expansions](paperlib/PolygonRays.lean#L134) produces both expansions if both projections are polygonal. It still assumes the selected split and compatible factorization.
3. **All asymmetry carried by atoms.** Write $\mu$ for the planar surface area measure and $\mu^*(T)=\mu(-T)$. If the nonatomic parts agree, [two_atoms](paperlib/OddAtoms.lean) detects an unequal pair and chooses a new centre making the support values equal at that pair. The second strict test must detect another pair. [two_spans](paperlib/AtomicFaces.lean) converts unequal atoms to unequal lengths. This includes infinitely many sides and permits an even diffuse background. The [paper](covariogram-dimension.tex#L2504) also treats an asymmetric absolutely continuous part. The argument below includes this case without requiring absolute continuity.
4. **Zero support ratio.** A positive-measure set in the selected chart with both front means converging and [vanishing rear ratio](paperlib/VanishingSector.lean) suffices by [direction_of_zero_set](paperlib/FrontMeans.lean#L66). No growth assumption at a single fixed normal or regularity of the opposite vertex is needed. The shift gives $K-q,L+q$ for $q\in Q$. [moved_zeros](paperlib/PairedShift.lean) keeps the zeros on the same factor.

## The diffuse case

A quotient surviving the first three tests has [a compact set of normals](paperlib/NormalSector.lean) of positive mass with no atoms at either orientation. On this set $\mu^*(T)\leq\theta\mu(T)$ for every measurable subset and some $\theta<1$. The construction gives a uniform lower bound on **centred** ball masses, a regular front point and a unique rear point. It allows singular measures. It supplies neither an interval of directions nor the corresponding one-sided inequalities on arbitrary arcs crossing the set.

Fix a single $q\in Q$ before choosing directions. The shifted bodies $K-q$ and $L+q$ project onto the same base. The following three steps prove [positive_contacts_ae](paperlib/FourReal.lean) whenever the zero-ratio test has not already settled the quotient. The exceptional set can depend on $q$.

**One-sided differentiation.** In an angular chart put $\nu=\mu^*$. [AngularRatios](paperlib/AngularRatios.lean) sends the nonatomic part of $\mu$ to a measure dominated by Lebesgue measure under $x\mapsto\mu((-\infty,x])$. For $s\ge0$ use the monotone function

$$
H(s)=\sup\{\nu(T): T\text{ is a lower set},\ \mu(T)\le s\}.
$$

At almost every selected direction the derivative of $H$ gives a single coefficient $a$ for both orientations of the short interval $I$ abutting the point. The estimate $|\nu(I)-a\mu(I)|\le\varepsilon\mu(I)$ uses open intervals and also holds when $\mu(I)=0$. [StrictRatio](paperlib/StrictRatio.lean) applies the density theorem to $\mu+\nu$ to obtain $0\le a\le\theta<1$ on the selected set. It never applies the subset bound to a whole interval crossing the set.

**From arc length to support.** [SharpStrip](paperlib/SharpStrip.lean) compares the length of the arc between supporting slopes with its projected length. For slopes within $\delta$ of the reference slope the multiplicative error in either direction is at most $1+\delta$. [SlopeSupport](paperlib/SlopeSupport.lean) selects extreme contacts at the endpoints. [SpanComparison](paperlib/SpanComparison.lean) sums the supporting-line inequalities along a partition. Together they give [the two support bounds](paperlib/SupportDifferentiation.lean) on a neighbourhood of the normal, as required by the [paper](covariogram-dimension.tex#L3055).

**From boundary values to four real means.** For a rational level strictly below the fibre volume at the pole, [BoundaryDensity](paperlib/BoundaryDensity.lean) controls the length of the missing boundary in a small ball. [CapColumns](paperlib/CapColumns.lean) places a rectangle of area $rh/8$ inside the cap of depth $h$ and bounds the projection of missing columns by missing boundary within radius $2r$. Thus [TraceCaps](paperlib/TraceCaps.lean) compares the missing area to the full cap even when the cap becomes very thin. The [exponential mean](paperlib/FrontDensity.lean) converges by applying this to [all rational levels](paperlib/VolumeTrace.lean). On $a>0$, [RearTransfer](paperlib/RearTransfer.lean) transfers the null exceptional sets at the opposite pole. Intersecting the sets for the two bodies gives all four means. The ratio can vary with the direction.

### Why scalar information stops short

At zero transverse frequency let $P,Q,R,S$ denote the four section volumes in the order $K_+,K_-,L_+,L_-$. The product and determinant impose $PQ=RS$ and $PR|A|^2=QS|B|^2$. For $0<a<1$, the choice $P=R=\sqrt a$, $Q=S=1$, $|A|=1$, $|B|=\sqrt a$ satisfies both while $P\ne S$. This tests the inference from two scalar identities. There is no claim that these data come from an ambiguous pair.

The argument compares the two endpoints of one transverse segment at a time. [vertical_spectrum_by_segments](paperlib/FourierSamples.lean#L195) uses the determinant at both endpoints. The origin eliminates the unknown ratio of coefficient moduli. [FourContacts.by_segments](paperlib/CrossedVolumes.lean) and [VerticalContacts.balance](paperlib/VerticalWindows.lean#L31) allow the phase, coefficients and subsequence to depend on the segment. [VerticalProfiles](paperlib/VerticalProfiles.lean) now supplies the required limits for each segment.

### Two checks on the logical interface

1. [ScaledAt](paperlib/ScaledTest.lean#L45) now tests sequences of zeros of a **single factor**. The earlier helper asked for arbitrary simultaneous zeros in this branch. [FixedTest](paperlib/FixedTest.lean#L63) supplies the common factor before the limiting argument and [PairedShift](paperlib/PairedShift.lean) preserves it. This change leaves `DirectionTest` unchanged.
2. [LiftPair](paperlib/PairedWindows.lean#L23) now receives a strict bend and a closed phase for the selected chord profile. An arbitrary rescaling need not produce a nonzero limiting coefficient. [ScaledTest](paperlib/ScaledTest.lean#L95) obtains the bend from `paired_profile`, preserves it through depth calibration and constructs the closed phase from the growth envelope. This happens before the application of `LiftPair`. [The nonvanishing argument](paperlib/ImproperEnds.lean#L16) then applies.

[PairedSlabs](paperlib/PairedSlabs.lean) uses one normalized frame for both tests. [Oblique](paperlib/Oblique.lean) computes the Jacobian and phase. [SlabEnds](paperlib/SlabEnds.lean) changes the signs of both scaled coordinates at the far pole. The [moving weights](paperlib/FourierTraces.lean) specialize to constant limiting weights at zero transverse frequency. [ComplexWindows](paperlib/ComplexWindows.lean) gives the transverse and tangential limits. In [ComplexLimits.lift](paperlib/CalibratedLimits.lean) the transverse comparison supplies the crossed section volumes before the tangential rows are aligned. [ResidualProjection.direction](paperlib/PositiveLimits.lean) closes the remaining quotient case.

Two AI reviewers checked the two helper hypotheses. Two further reviewers who did not write the proofs examined the two orientations and the transfer of exceptional sets. They found no circular dependence on the geometric implication. The Lean proof fixes one origin before discarding null sets. It does not assert the stronger uniform selection across shifts considered in the [manuscript](covariogram-dimension.tex#L4083).

The [contact summary](covariogram-dimension.tex#L4429) and [two-profile summary](covariogram-dimension.tex#L5809) describe the passage to the four physical integrals and the simultaneous limits at the two ends.

## Adversarial review of the paper

Four AI reviewers independently examined separate parts of the proof for counterexamples, quantifier errors and circular uses of later conclusions. Their joint scope was the dependency chain for the full claim. No fatal gap was identified in the passages examined. This provides no guarantee that every intermediate inference is correct. Human peer review remains outstanding.

| Reviewer and source | Failure tested | Finding |
| --- | --- | --- |
| Factorization and ranks · [width](covariogram-width.tex#L134), [factor appendix](factor-section.tex#L5), [dimension](covariogram-dimension.tex#L96) | Importing a dimension-three conclusion, changing the growth subsequence, losing a rank case | The line factorization is the dimension-independent part of [Liu et al., Lemma 3.1(i)](https://arxiv.org/pdf/2612.06120v1#page=10). The rank argument retains the selected pair. The remaining intersection is two-dimensional. |
| Angular estimates · [contact comparison](covariogram-dimension.tex#L3869), [arbitrary angular measures](covariogram-dimension.tex#L4083) | Assuming finite energy, exchanging pointwise and uniform estimates, using the product conclusion in the zero argument | The last selection uses the local mass estimates and a counting argument. The contact identity is obtained separately. The shared-factor condition is essential. The Lean construction of the selected directions and the physical limits is described above. |
| Geometry · [two polynomial factors](covariogram-dimension.tex#L2818), [section arguments](covariogram-dimension.tex#L4643) | Vanishing areas, incompatible normalizations, passing from selected fibres to all fibres | The proof needs the positive-area and alignment arguments. The restricted grids alone do not prove directness. Two textual corrections are recorded below. |
| Fourier and polygon alternative · [finite-ray test](paperlib/PolygonRaysComplete.lean#L52), [later use](covariogram-dimension.tex#L7304) | Crossing a double root, counting only one orientation, changing the common factor | The crossing can exchange branches. Both directions of the ray must be counted with the same factor. The optional four-ray subdivision in [the numerical appendix](covariogram-dimension.tex#L4616) was not rerun. |

### Corrections to the appendices

The [first argument](covariogram-dimension.tex#L2878) is an alternative. The [curvature proposition](covariogram-dimension.tex#L6163) is separate. Neither is needed for the formal implication above.

* [Indecomposability](covariogram-dimension.tex#L4627) now justifies why failure of the product conclusion forces $K-K$ to be indecomposable. For an inequivalent pair of equal covariogram, [productPair_iff_splits](paperlib/IrreducibleSix.lean#L38) and [productPair_iff_sixProducts](paperlib/SelectedSix.lean#L36) give precisely that implication. Indeed equal covariograms give $K-K=L-L$. A split of this difference body transfers to $K$ and $L$ as Minkowski summands of their respective difference bodies. Apply the lower-dimensional classifications to the corresponding components and regroup them by sign, as in [Splits.direct](paperlib/DifferenceProduct.lean#L117). The [decomposition result of Bianchi, Theorem 9.1](https://arxiv.org/pdf/0805.1605#page=30) concerns a pre-existing split.
* [Contact regularity](covariogram-dimension.tex#L6176) uses $C^2$ regularity of $h_U,h_{U'}$ near $n$ and of $h_V,h_{V'}$ near $-n$. Differentiability at these normals gives singleton contact faces. Compactness then confines the small overlap to a neighbourhood of the contact. This also removes a reliance on global strict convexity, which a Minkowski sum with a segment need not have.

## Evidence and scope

The [14 December public version](https://zenodo.org/records/25215074) already states [the classification on paper](https://github.com/isaack31/covariogram-lean/blob/v1.0.0/matheron/covariogram-dimension.tex#L4063-L4073). Its [Lean theorem](https://github.com/isaack31/covariogram-lean/blob/v1.0.0/matheron/paperlib/SlopePolynomial.lean#L207-L222) requires two further inputs. The change here is their elimination. [Liu, Lu, Sun and Yang](https://arxiv.org/abs/2612.06120) address dimension three. The search on 21 December did not establish priority. The code and the paper have undergone AI-assisted checks, including independent readings of the final statement and the factorization argument. Human peer review remains outstanding.

A fresh build in an ephemeral Modal sandbox used Lean 4.36.0 and FormalPapers at `73c76b4ba5589d4214cc55baeacc7d3984d29c86`. The [targeted audit](paperlib/SixAudit.lean) checks both forms of the theorem and the [full audit](paperlib/SurfaceAudit.lean) checks all public declarations in the project namespace. Both reject transitive dependencies on axioms outside the [same allowlist](VerifyAxioms.lean).

The [geometric reduction](paperlib/RayFrontier.lean#L34) preserves the [theorem statement](paperlib/ClassificationSix.lean#L12) and the shared [sublevel estimate](paperlib/FaceDepth.lean#L58) in transverse dimensions one and five. The reported timings refer to a parallel test harness on Modal. The distributed shell verifier runs sequentially. The focused run began with an empty project cache. It built 977 prerequisites and checked both statements in `SixAudit` in 578 seconds with 12 parallel jobs. The full plan covers 1,089 modules including `SixAudit` and `SurfaceAudit`. Its audit checked the transitive axioms of 7,477 declarations. Warnings were treated as errors. All 978 focused `.olean` files were byte-identical across the incremental build, the clean targeted build and the full run. The distributed Lean sources, the shell verifier and the two classification sources match the tested copies byte for byte.

An experimental batch driver crashed during replay. Separate runs of the standard `leanchecker` executable successfully replayed `VerifyAxioms`, `RayFrontier`, `ClassificationSix`, `SixAudit` and `SurfaceAudit` from their imports. A separate cumulative check started from the compiled external libraries, verified that `Matheron.classification_six` was absent, and replayed all 1,089 modules of the full plan in dependency order. The resulting kernel environment contained both versions of the theorem. Finally, `leanchecker --fresh SixAudit` replayed the focused audit and its imports from an empty kernel environment. These checks use Lean’s own kernel.

With downloaded archives already available, selective restoration reduced the unpacked `.lake/build/lib/lean/PaperLib` directory from 85,809 compiled modules (225 GiB) to 69 (180 MiB). The measurement excludes the archives, Mathlib and TauCeti. With the project cache populated, the median verification time was 5 seconds for the focused check and 11 seconds for the full check. Each mode ran three times in the same sandbox with 12 jobs, a temporary local cache and a fresh audit at each run. These figures exclude dependency installation, remote volume synchronization and kernel replay.

From the repository root, run `sh matheron/paperlib/verify.sh --six /path/to/formal-papers` with the pinned checkout and its dependencies. Omit `--six` to check the full project. After a focused build, use the directory `.lake/build/matheron-4.36-six` and the pinned dependencies on the Lean search path. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

```lean
import SixAudit

#check Matheron.classification_six
#print Matheron.Body
#print Matheron.covariogram
#print Matheron.Equivalent
#print Matheron.SixProducts
#print axioms Matheron.direction_tests_of_overlap
#print axioms Matheron.classification_six_of_polygon_rays
#print axioms Matheron.DoubleTilt.polygon_ray_test
#print axioms Matheron.classification_six
#print axioms Matheron.classification_six_expanded
```
