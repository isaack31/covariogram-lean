# Lean verification of covariogram uniqueness

[LowDimension.lean](paperlib/LowDimension.lean) proves `Matheron.uniqueness_three` for arbitrary convex bodies in $\mathbb R^3$. Its only arguments are two proofs of `Body` and equality of covariograms. This is the conclusion announced by [Liu, Lu, Sun and Yang](https://arxiv.org/abs/2612.06120v1). The full proof in this repository uses the analytic bridge and a different last step.

The [main theorem](../output/pdf/covariogram-width.pdf) is proved end to end in **Lean 4.36.0**. Its two conclusions are [`Matheron.Ambiguous.diameter_gt` and `Matheron.sharp_infimum`](paperlib/SharpCriterion.lean). See [reproduction](#reproduction) to run this verification.

For $n\ge2$ let $K,L$ be compact convex subsets of $\mathbb R^n$ with nonempty interior. [`Matheron.Surface.uniqueness`](paperlib/Criterion.lean) assumes $g_K=g_L$ and $D(K)\le2\sqrt2\,r(K)$. It proves equivalence under a translation or point reflection. For $n\ge4$, `Matheron.sharp_infimum` identifies the greatest lower bound of the ratios of ambiguous bodies and excludes equality. Neither result takes an analytic estimate, a factorization, a measure comparison or a limiting field as input.

## What is proved

Names are relative to `Matheron`, or to `Matheron.Surface` for the area-measure results. Conditional entries are intermediate implications. Their input propositions are constructed in the full proof.

| Declaration | Result | Scope |
|---|---|---|
| [Surface.uniqueness](paperlib/Criterion.lean) | Uniqueness up to translation and central reflection at or below the threshold. | $n\ge2$ |
| [Ambiguous.diameter_gt](paperlib/SharpCriterion.lean) | Every ambiguous body satisfies $D(K)>2\sqrt2\,r(K)$. | $n\ge2$ |
| [sharp_infimum](paperlib/SharpCriterion.lean) | The infimum of all ambiguous ratios in $\mathbb R^n$ is $2\sqrt2$ and is never attained. | $n\ge4$ |
| [Products.sharp_infimum](paperlib/SharpCriterion.lean) | The same conclusion for the Hilbert product of dimensions $2$ and $d+2$. | Every $d\in\mathbb N$ |
| [Body.inball and Body.le_inradius](Radius.lean) | The largest inscribed radius is positive, attained and bounds all other inscribed radii. | Nontrivial ambient space |
| [widths_of_covariogram](Widths.lean) | Equal covariograms imply equal widths at every vector, with arbitrary independent centres. | Unconditional |
| [exponential_product_of_covariogram](Transforms.lean) | For every continuous real-linear $z:E\to\mathbb C$, equal covariograms imply $Z_K(z)Z_K(-z)=Z_L(z)Z_L(-z)$. | Unconditional |
| [Body.laplace_limit](Laplace.lean) | For each $u$, $\log Z_K(tu)/t\to h_K(u)$ as real $t\to+\infty$. | Unconditional |
| [PotentialFamily.subsequence and integrals](Compactness.lean) | Normalized functions with gradients in a fixed translated body have a subsequence converging on the sphere and against all continuous tests. | Given the gradient bounds |
| [moments_of_factors](Scaling.lean) | One common even correction and both limiting moment identities at every pair of centres. | Conditional on `FactorData` |
| [evenTests_of_moments](Reduction.lean) | The even tests follow by moving one centre and bounding the correction. | Conditional on the family of boundary moments |
| [ShiftPair.gradients and ShiftPair.common](Shifts.lean) | Both gradient ranges and the common even correction. | Given the shifted first moments and quadratic identity |
| [SmoothTests.exitTests](Radial.lean) | The full radial weight and every centre from smooth interior cutoffs at zero. | Given smooth limits, the gradient bound and the even tests |
| [evenTests_of_covariogram](paperlib/Even.lean) | The canonical area measures agree on all continuous even tests. | Unconditional in the Euclidean extension |
| [translate_of_centrally_symmetric](paperlib/Criterion.lean) | If the first body has a centre of symmetry, the partner is its translate. | Unconditional for $n\ge2$, with no diameter restriction |
| [Products.model_dimension](Sharpness.lean) | The Euclidean product model has real dimension $d+4$ for each natural number $d$. | Unconditional |
| [Products.covariogram_flip](Sharpness.lean) | Reflecting just the second factor leaves the covariogram of the product unchanged at every displacement. | Unconditional for products that are bodies |
| [Products.sharpness](Sharpness.lean) | For $c>\sqrt2$ an ambiguous body satisfies $B\subseteq K\subseteq cB$, $D(K)=2c$ and $r(K)=(c/\sqrt2+1)/2$. | Unconditional |
| [Products.arbitrarily_close](Threshold.lean) | For any $b>2\sqrt2$ there is an ambiguous body with $2\sqrt2<D(K)/r(K)<b$ in each dimension $d+4$. | Unconditional |
| [Surface.analyticBridge](paperlib/Criterion.lean) | The two area measures give strict tests and all boundary moments for equal covariograms. | $n\ge2$ |
| [classification_four](paperlib/ClassificationFour.lean) and [ambiguous_four_iff](paperlib/ClassificationFour.lean) | Two asymmetric planar factors characterize ambiguity for a pair or a single body. | $n=4$ |
| [classification_five](paperlib/ClassificationFive.lean) and [ambiguous_five_iff](paperlib/ClassificationFive.lean) | Asymmetric factors of dimensions two and three characterize ambiguity for a pair or a single body. | $n=5$ |
| [AmbiguousSplit.shared_line](paperlib/SharedLine.lean) | A line of intersection suffices for directness given the two smaller classifications. | Conditional induction step |
| [six_frontier](paperlib/SixFrontier.lean) | A failure requires two summands of dimension four meeting in a plane and evading both section tests. | $n=6$ |
| [SectionVolumeTest.fixed](paperlib/SectionVolume.lean) | Equal positive section volumes after a common thickening and a symmetric reference section force translates of a fixed section. | Any finite dimension |
| [Fibre.Modes.prism_of_covariogram](paperlib/PlaneTransforms.lean) | One of the projected sets is a sheared prism under the transform hypotheses. | Conditional, $n=6$ |
| [productPair_iff_splits](paperlib/IrreducibleSix.lean) | For an inequivalent partner with the same covariogram, a product description is equivalent to decomposability of the difference body. | $n=6$ |
| [productPair_of_uniform](paperlib/IrreducibleSix.lean) | Constant positive section areas after a common thickening suffice for a product, without a symmetric section. | $n=6$, opposite summand of rank four |
| [Boundary.product_of_boundary](paperlib/BoundaryTest.lean) | Constant boundary trace almost everywhere gives a product under the first variation identity. | Conditional, $n=6$ |
| [Fibre.Square.three_terms](paperlib/SquareModes.lean) | The diagonal transform for a fixed convex set enlarged by a square has three exponential modes. | Planar, nonresonant frequency |
| [productPair_of_modes](paperlib/ModeProduct.lean) | One scale is constant and the original pair has a product description. | Conditional, $n=6$ |
| [Boundary.product_of_five_areas](paperlib/FiveAreas.lean) | Three equally large positive vertex sections and upper bounds at two edge midpoints force a product when the vertex sections generate the summand. | $n=6$, triangular base |
| [Boundary.product_of_supports](paperlib/BoundaryWitness.lean) | Supporting inequalities at one section and a boundary lower bound suffice for a product. | $n=6$ |
| [IrreducibleOverlap.no_parallel](paperlib/ParallelRemainders.lean) | Neither summand can have parallel segment remainders after removing a common symmetric set. | $n=6$ |
| [productPair_of_parallelograms](paperlib/RemainingSix.lean) | At least one scale is constant for homothetic parallelograms in a common frame. The pair is a product pair. | $n=6$, asymmetric quotient bases |
| [productPair_of_parallel_sections](paperlib/RemainingSix.lean) | The same conclusion holds after a fixed symmetric thickening of each family. | $n=6$, asymmetric quotient bases |
| [Mean.selected_means](paperlib/MeanLaw.lean) | The same selected summands have asymmetric bases, symmetric mean sections and horizontal odd area measures in every adapted frame. | $n=6$, inequivalent bodies with equal covariogram |
| [Wall.boundary_pair](paperlib/WallTest.lean) | Either constant boundary area almost everywhere or a nonpositive signed test gives a product. | $n=6$, selected rank-four summands and the opposite mean |
| [Wall.boundary_frontier](paperlib/WallTest.lean) | Every exception admits a split for which both boundary profiles vary and both signed tests are strictly positive. | $n=6$ |
| [Mean.product_of_thick](paperlib/MeanThick.lean) | Both fixed terms are centrally symmetric, one scale is constant and the pair is a product. | $n=6$, selected rank-four summands and a common parallelogram frame |
| [Mean.mean_frontier](paperlib/MeanLaw.lean) | A failure admits an adapted frame and excludes the two thickened families in all common coordinates. | $n=6$ |
| [productPair_of_homothetic_sections](paperlib/HomotheticSections.lean) | Homothetic fibres with a common affine coordinate of their symmetry centres force one constant scale and directness. | $n=6$, possibly distinct centrally symmetric templates |
| [moment_frontier](paperlib/HomotheticSections.lean) | Both strict boundary tests and exclusion of these homothetic families on the same split. | $n=6$ |
| [disk_obstruction](paperlib/TransportObstruction.lean) | Some compact pair of sets of normals violates the disk integral identity. | $n=6$, regular first charts and injective second charts with varying radius |
| [collapsed_means](paperlib/TransportObstruction.lean) | If the integral identity holds, there is a direction with no two distinct conditional means. | $n=6$, regular first charts, continuous second charts |
| [horizontal_frontier](paperlib/HorizontalModels.lean) | Any failure has a split on which every continuous homothetic description forces symmetry of both templates and a planar obstruction. | $n=6$, no centre hypothesis |
| [planar_alternative](paperlib/HorizontalReduction.lean) | A constant scale and a product, or an asymmetric base with both moment identities. | $n=6$, continuous scales and centred templates |
| [product_of_affine_scales](paperlib/HorizontalSeparation.lean) | One scale is constant and the pair is a product. | $n=6$, affine scales and centred templates |
| [TwoEven.intersection](paperlib/HorizontalLens.lean) | Both powers give the same integrals on each overlap when read in either copy. | A compact convex planar base, continuous scale and two even moments |
| [FirstRatio.rigidity](paperlib/LensRigidity.lean) | Evenness of the first normalized ratio forces a common centre. On a triangle it forces constancy. | A continuous nonconstant concave scale on a triangular base or with elliptic levels or contracting superlevels |
| [FirstRatio.maximum_faces](paperlib/LensMaximum.lean) | Opposite faces contained in the maximum set have equal length. | Continuous nonconstant concave profile, even first ratio |
| [FirstRatio.polygon](paperlib/LensPolygon.lean) | The first ratio forces a common centre. | Polygon and varying continuous concave profile with strict concavity or no submaximal boundary band |
| [cutKernel_obstruction](paperlib/LensKernel.lean) | The edge contribution contradicts evenness of a translated pairing. | Two jumps, integrable end strips, compact BV interior, growth at the long face and cancellation at the ends |
| [product_of_profiles](paperlib/LensRigidity.lean) | One scale is constant and the pair is a product. | $n=6$, selected split, continuous scales and a geometric condition on each side |
| [remaining_six](paperlib/RemainingSix.lean) | Necessary conditions for an exception, including strict interior inequalities on both bases. | $n=6$ |
| [Ambiguous.four_independent](paperlib/LowDimension.lean) | Two normals of each sign form an independent family of four. | $n\ge2$ |
| [ambiguity_iff_four_le](paperlib/LowDimension.lean) | An ambiguous body exists in dimension $n$ exactly when $4\le n$. | $n\ge2$ |
| [uniqueness_of_symmetric_faces](paperlib/SupportFaces.lean) | For every unit normal at least one of the opposite faces has a centre of symmetry. | Sufficient for uniqueness, $n\ge2$ |
| [uniqueness_of_small_faces](paperlib/SupportFaces.lean) | Every exposed face for a unit normal has diameter at most twice the inradius. | Sufficient for uniqueness, $n\ge2$ |
| [difference_stability](paperlib/DifferenceStability.lean) | The Hausdorff distance of the difference bodies is at most $sD$ if both diameters are at most $D$ and errors at zero overlaps are less than $s^n$ times the smaller volume. | $0\le s\le1$ |
| [Ambiguous.rectangle](paperlib/SupportFaces.lean) | Two unit directions, distinct even up to sign, map the body onto a nondegenerate rectangle in support coordinates. | $n\ge2$ |

[SupportFaces.lean](paperlib/SupportFaces.lean) proves uniqueness for a strictly convex first body and, separately, for a first body with a unique supporting unit normal at every boundary point. [SharpCriterion.lean](paperlib/SharpCriterion.lean) also proves the criterion after a linear change of coordinates, including the two ellipsoid inclusions with possibly different centres. The signed-measure formulation of Proposition 2 and the separate argument with twelve vertices in dimension three are outside these declarations.

### Classification in dimension four

[ClassificationFour.lean](paperlib/ClassificationFour.lean) proves `Matheron.classification_four` for two bodies in Euclidean four-space. The left side is equality of their covariograms together with inequivalence. The right side uses a single real linear equivalence onto two coordinate planes, two translations and a reflection of the second factor. Both planar sets are compact and convex, have nonempty interior and have no centre of symmetry. No diameter bound, smoothness or given decomposition is required. The single-body statement `ambiguous_four_iff` constructs a partner by reflecting one factor.

The proof of Theorem 2 of the [second manuscript](../output/pdf/covariogram-dimension.pdf) has four parts.

1. [GrowthReduction.lean](paperlib/GrowthReduction.lean) ties the physical fields to the entire factors and extracts two real rates using one sequence. The finite means in [LogGrid.lean](paperlib/LogGrid.lean) are invariant under a fixed shift of logarithmic scale in the limit. [MeanTests.lean](paperlib/MeanTests.lean) passes the odd boundary tests to the same limits.
2. [LogEnvelope.lean](paperlib/LogEnvelope.lean) truncates the logarithm at zeros. [RayLimit.lean](paperlib/RayLimit.lean) uses the product bound and [Vitali's theorem on a disk](paperlib/RealDiameter.lean) to majorize the scaled logarithms on complex rays. [AnalyticDisk.lean](paperlib/AnalyticDisk.lean) only needs that upper estimate. [DiskConvex.lean](paperlib/DiskConvex.lean) rules out a strict midpoint violation by a quadratic upper support.
3. [SupportSummands.lean](paperlib/SupportSummands.lean) applies Hahn–Banach to split vectors on the diagonal. [RateSigns.lean](paperlib/RateSigns.lean) proves that each extremal sign forces a zero width of the opposite summand. [MinkowskiSplit.lean](paperlib/MinkowskiSplit.lean) obtains these conclusions from the covariogram alone and applies [ProductSplit.lean](paperlib/ProductSplit.lean).
4. [ProductCoordinates.lean](paperlib/ProductCoordinates.lean) checks both directions of the symmetry condition and all geometric properties of the factors. [ProductVolume.lean](paperlib/ProductVolume.lean) maps the overlap sets to one another by a translated linear involution with absolute determinant one.

### Classification in dimension five

[ClassificationFive.lean](paperlib/ClassificationFive.lean) proves both directions of Theorem 7 of the [second manuscript](../output/pdf/covariogram-dimension.pdf#page=5). For two convex bodies in Euclidean five-space, `Matheron.classification_five` characterizes equality of covariograms together with inequivalence. In common invertible linear coordinates and after independent translations the first body is $A\times B$, where $A$ is planar and $B$ is three-dimensional. Each is a compact convex body with nonempty interior and without a centre of symmetry. The second body is either $A\times(-B)$ or $(-A)\times B$. The single-body statement `Matheron.ambiguous_five_iff` takes only a proof of `Body K`. The two orientations of the pair matter because equivalence permits a translation or point reflection, while the conclusion describes the given sets themselves.

1. [SharedFive.lean](paperlib/SharedFive.lean) completes the four independent normals to a coordinate system. Both summands have horizontal projections with interior. A summand may be the graph of an affine function.
2. [IntervalExtrusion.lean](paperlib/IntervalExtrusion.lean) and [FibreIntegral.lean](paperlib/FibreIntegral.lean) prove the formula for the transform of a sum along the common line. Empty sections and points are allowed. [FibreDefect.lean](paperlib/FibreDefect.lean) factors the discrepancy of the two products. [FibreAlternative.lean](paperlib/FibreAlternative.lean) proves that a single choice of side works at every frequency and for every compact convex test set of the chosen dimension.
3. [TransformConverse.lean](paperlib/TransformConverse.lean) recovers equality at every displacement from equality of exponential products. [TransformCoordinates.lean](paperlib/TransformCoordinates.lean) accounts for the change of Haar measure. [FibreTransfer.lean](paperlib/FibreTransfer.lean) ties this equivalence to the two sums in their shared coordinates.
4. [AuxiliaryProduct.lean](paperlib/AuxiliaryProduct.lean) constructs the test pair in Euclidean four-space, checks nonempty interior and inequivalence, then applies the four-dimensional classification. [Mixing.lean](paperlib/Mixing.lean) passes the product structure to each summand by cancellation.
5. [TriangleMix.lean](paperlib/TriangleMix.lean) puts the entire test triangle in one factor plane. [Prism.lean](paperlib/Prism.lean) proves that after a shear all nonempty vertical sections of the other summand are one fixed interval. [ShearProduct.lean](paperlib/ShearProduct.lean) absorbs the interval into the remaining factor and keeps track of which factor is reflected.

### A shared line in arbitrary dimension

[DirectPair.lean](paperlib/DirectPair.lean) encodes the product by an idempotent linear projection. The first body is closed under mixing the two components and the second is a translate of the first with the complementary component negated. [DirectCoordinates.lean](paperlib/DirectCoordinates.lean) turns this description into a display in complementary subspaces, proves asymmetry of the factors for an inequivalent pair and proves the converse for such a display.

[SummandRank.lean](paperlib/SummandRank.lean) bounds the summand dimensions by $n-2$. In the split provided by the two normal classes, neither quotient of the first body by the opposite directions has a centre. Indeed, any such centre would make the support midpoints linear on a whole sign class.

For a one-dimensional intersection, [SharedLine.lean](paperlib/SharedLine.lean) uses two quotient maps and one height coordinate. [LineCharts.lean](paperlib/LineCharts.lean) handles the translations. The triangular test needs only the classifications in the dimensions of each summand plus one. [RemoveTriangle.lean](paperlib/RemoveTriangle.lean) shows which projection kills the entire triangle plane and cancels that test summand. [TransferDirect.lean](paperlib/TransferDirect.lean) carries the resulting projection back to the original pair. Together with `AmbiguousSplit.of_line` this proves Lemma 8 of the manuscript.

### Dimension six

The [current formal statement of Corollary 59](#the-conditional-classification-in-dimension-six) proves the product examples unconditionally. For the converse it specifies two further hypotheses.

The [first reduction](paperlib/SixFrontier.lean) leaves a pair $K=P+Q$, $L=P-Q$ with $P$ and $Q$ of dimension four, a common direction plane, and two asymmetric quotient bases. The stronger formulation in [IrreducibleSix.lean](paperlib/IrreducibleSix.lean) is

$$
g_K=g_L,\quad K\not\sim L
\quad\Longrightarrow\quad
\big(\mathrm{ProductPair}(K,L)\ \Longleftrightarrow\ \mathrm{Splits}(K-K)\big).
$$

Here `Splits` means closure under mixing the components of any two points with respect to a common linear projection other than zero or the identity. Its factors may be symmetric. For `ProductPair`, both factors must be asymmetric. The open implication in this approach is that ambiguity forces a nontrivial splitting of the difference body.

For the transfer of a given decomposition the proof follows [Bianchi, Theorem 9.1](https://arxiv.org/pdf/0805.1605#page=30). Each summand inherits closure under mixing by convex cancellation. In particular both $K$ and $L$ split along the same axes. [FactorVolume.lean](paperlib/FactorVolume.lean) recovers the individual covariograms. A proportionality factor disappears by comparing the value at zero and the integral of each covariogram. [FactorDirect.lean](paperlib/FactorDirect.lean) handles segments, applies the lower-dimensional results up to dimension five, and combines the factor reflections into one projection. [DifferenceProduct.lean](paperlib/DifferenceProduct.lean) transfers the conclusion back to the original coordinates.

**Constant areas.** In [SectionVolume.lean](paperlib/SectionVolume.lean) equality in Brunn–Minkowski and cancellation turn a common positive volume after a fixed thickening into translates. The original `SectionVolumeTest` uses one symmetric section to identify the reflected factor directly in any dimension. In dimension six, [UniformSections.lean](paperlib/UniformSections.lean) only needs to split $K$. Translations of the common section form an affine graph, which splits off even if the common section has no centre. The criterion on $K-K$ then gives directness. The same argument applies to either summand and to every nonzero proper section direction of $K$ itself.

**Boundary areas.** Fix a symmetric thickening $T$ in the common plane and project the first summand by $p$ onto a plane with kernel $\operatorname{dir} Q$. Write $D_s$ for the projection of points whose thickened section has area at least $s$. For $P_t=(1-t)P+t(-P)$, let $D_{t,s}$ denote the analogous level with the same $T$. Our excess is $V(t)=\int_c^\infty |D_{t,s}|\,ds$. Here $T$ is centred at zero. The physical volume interpretation uses product measure in the base and fibre coordinates. The definition of $V$ itself uses only the integral of the level areas. The following pieces are checked.

1. [BoundaryMinimum.lean](paperlib/BoundaryMinimum.lean) proves compactness of the superlevels and uses Krein–Milman to propagate an almost-everywhere boundary lower bound to the entire base. The boundary measure must have support containing the frontier.
2. [BoundaryLayers.lean](paperlib/BoundaryLayers.lean) proves $(1-t)D_s+t(-D_s)\subseteq D_{t,s}$ and integrates the area gains. [BoundaryVariation.lean](paperlib/BoundaryVariation.lean) proves the planar quadratic identity for every compact convex level, including empty and degenerate levels. If $V'(0+)\le0$, the integral of the midpoint gains vanishes.
3. [BoundaryLevels.lean](paperlib/BoundaryLevels.lean) and [BoundaryArea.lean](paperlib/BoundaryArea.lean) prove rigidity without a Hausdorff limit. If any section is larger than $c$, concavity of the square root of the area puts a common contracted copy of the base in every level just above $c$. The midpoint symmetrization of that copy still has larger area than the whole asymmetric base. This gives a positive integral, a contradiction.

[BoundaryTest.lean](paperlib/BoundaryTest.lean) takes the first variation identity as a hypothesis for a general thickening. For the opposite mean section, [WallTest.lean](paperlib/WallTest.lean) derives it and proves both sufficient conditions of [Proposition 11](../output/pdf/covariogram-dimension.pdf#page=11). Its proof uses the interpolation of the already enlarged body $H$ with $-H$. No choice of centre for the mean is needed.

Write $D=pH$, $f(x)=|H_x|$, $c=\inf_D f$, $H_t=(1-t)H+t(-H)$ and $D_t=(1-t)D+t(-D)$. With $\nu$ the outer normal, the checked identity is

$$
\left.\frac{d}{dt}\right|_{0+}\bigl(|H_t|-c|D_t|\bigr)
=\int_{\partial D}(f(x)-c)\bigl(h_D(-\nu)-h_D(\nu)\bigr)\,d\mathcal H^1(x).
$$

1. [WallExit](paperlib/WallExit.lean) tests whether $pz+t\,pC$ leaves $D$ for a compact convex test $C$ containing zero. At a regular point with normal $u$ the scaled exit depth tends to $h_C(u)$ if $u$ annihilates the kernel of $p$. Otherwise a vertical correction keeps the projection fixed and moves the whole test inward. [WallBand](paperlib/WallBand.lean) bounds the strip uniformly and removes the single threshold depth in each radial coordinate. [WallLimit](paperlib/WallLimit.lean) passes to the limit for bounded measurable densities with radial traces.
2. [WallSections](paperlib/WallSections.lean) proves that the true section areas give these traces, even at zero-area sections. [WallProjection](paperlib/WallProjection.lean) evaluates the same strip by Fubini. [WallFlux](paperlib/WallFlux.lean) removes the restriction on $C$ by adding and cancelling a ball. [WallOdd](paperlib/WallOdd.lean) passes from continuous odd tests to restriction to the horizontal normals.
3. [WallVariation](paperlib/WallVariation.lean) subtracts the interpolation of $H$ with itself to cancel the scaling term. [WallFormula](paperlib/WallFormula.lean) cancels the Jacobian of the four-dimensional coordinates and subtracts the variation of $c|D_t|$. The boundary law carries the point and normal together. Its pushforward to points is arc length. Uniqueness of the right derivative makes the integral independent of the parametrization.
4. [WallLayers](paperlib/WallLayers.lean) identifies the excess with the integral of levels above $c$ and applies the midpoint gain argument. [WallBoundary](paperlib/WallBoundary.lean) handles constancy almost everywhere for arc length. Upper semicontinuity and concavity propagate the lower bound. [WallFrame](paperlib/WallFrame.lean) proves full dimension and asymmetry of the base. [WallUniform](paperlib/WallUniform.lean) transfers constant positive area to the original common plane, where the volume scale is the same for all sections.

The criterion uses the split selected by the sign classes. In `Wall.boundary_frontier` the caller supplies only two inequivalent bodies with equal covariogram and the failure of the product description. The proof selects one split, exhibits an adapted frame and derives the strict obstructions on **both** sides in **every** adapted frame of that split.

**Mean fibres.** [SignVariation.lean](paperlib/SignVariation.lean) uses the same factorization rates for the split and for localization of the odd variations of both bodies. The condition `Balanced` on a given split captures the resulting equality for tests with even support on the two orthogonal complements. It is proved during selection. The statement for an arbitrary `AmbiguousSplit` without these witnesses would be stronger.

[MeanSupport.lean](paperlib/MeanSupport.lean) constructs the mean from the compact graph, with support function equal to the normalized integral. [MeanIntegral.lean](paperlib/MeanIntegral.lean) commutes this integral with mixed area. [MeanReduction.lean](paperlib/MeanReduction.lean) integrates one family of sections out exactly. The correction is the projected area times the difference between the integral of the section areas and the base area times the area of the mean. [MeanCoordinates.lean](paperlib/MeanCoordinates.lean) includes the Jacobian of the chart. The correction cancels for reflected tests with the same horizontal projection in [MeanTransfer.lean](paperlib/MeanTransfer.lean).

Applying the vertical tests to both signs in [MeanSymmetry.lean](paperlib/MeanSymmetry.lean) gives zero odd mixed area for each mean. [MixedPlane.lean](paperlib/MixedPlane.lean) adds the unit disk, uses the equality case of Brunn–Minkowski, and cancels the disk. This works even for a segment or point. [OddDensity.lean](paperlib/OddDensity.lean) and [OddMeasure.lean](paperlib/OddMeasure.lean) give the weak support statement of [Lemma 10](../output/pdf/covariogram-dimension.pdf#page=10). Every continuous odd test vanishing on the covectors that annihilate the vertical plane integrates to zero against the surface area measure. [MeanLaw.lean](paperlib/MeanLaw.lean) quantifies over all adapted frames and supplies a frame in the exceptional rank configuration.

[BoundaryWitness.lean](paperlib/BoundaryWitness.lean) gives a separate criterion with no derivative hypothesis. Let $c>0$ be a lower bound almost everywhere on the boundary. If the area over a single interior point is at most $c$, extend the segment from any other base point through that point. Concavity of the square root forces the area at the other point to be $c$. A set of half-spaces can certify the upper bound. Each form must bound the summand globally, their restrictions must cut out the reference section, and each form must be nondecreasing along a common displacement into the base. Subtracting the displacement maps the new section into the reference section, an inclusion preserved by thickening. For polytopes this can use finitely many inequalities.

**Five boundary sections.** [FiveAreas.lean](paperlib/FiveAreas.lean) assumes that $P$ is the convex hull of three coset sections parallel to the directions of $Q$. Full dimension of $P+Q$ and rank four of $Q$ force the three images in the quotient to span a triangle. Measure the sections at the vertices and the midpoints of the two edges through one chosen vertex. All five may use a common convex thickening. Equal positive vertex areas and midpoint areas bounded above by that value suffice. The midpoint inequality in Brunn–Minkowski must be an equality on each tested edge. [SectionVolume.lean](paperlib/SectionVolume.lean) then cancels the thickening and identifies all three original sections up to translation. Their convex hull splits as a fixed section plus a triangle. Full dimension forces the triangle directions to be complementary to those of $Q$. This argument allows a nonsymmetric fixed section. An arbitrary summand over a triangle can have extra extreme points above the interior, so the hull assumption matters.

**Parallel remainders.** [Reassignment.lean](paperlib/Reassignment.lean) moves an origin-symmetric summand $C$ from $P$ to $Q$ while preserving both $P+Q$ and $P-Q$. If $C$ lies in the directions of $Q$ and the remaining summand has rank at most three, the new directions meet in at most a line. [ParallelRemainders.lean](paperlib/ParallelRemainders.lean) verifies this rank bound by convex cancellation. Erode $P$ by $C$. If each original section is $C$ plus a possibly degenerate interval parallel to a fixed line, the secants of the erosion parallel to the common plane all lie on that line. Only one family needs to have this property.

**Variable parallelograms.** In [RemainingSix.lean](paperlib/RemainingSix.lean), `productPair_of_parallelograms` starts from the ambiguous split, ranks four, the two asymmetric quotient bases, and a common system of coordinates on the intersection plane. Each section is a translate of $[-r(x),r(x)]^2$ or $[-s(y),s(y)]^2$. Both scale functions are nonnegative and may vanish. At least one is constant, and the original pair has a product description. `productPair_of_parallel_sections` also allows fixed compact convex terms $M,N$ symmetric about zero. Translating either term into its section centres has no effect on the hypothesis.

1. [SquareRegularity.lean](paperlib/SquareRegularity.lean) recovers the centre coordinate and radius from the extrema of $w_1+w_2$ in a section. Compact upper levels give measurable functions. Concavity gives interior continuity. [SquareFamilies.lean](paperlib/SquareFamilies.lean) builds the common chart and projected sources from the original split. [SquareSum.lean](paperlib/SquareSum.lean) computes the sections of both the sum and the difference.
2. [SquareModes.lean](paperlib/SquareModes.lean) integrates two successive extrusions. [SquareCoefficients.lean](paperlib/SquareCoefficients.lean) evaluates the three numerators at zero as $(4,-8,4)$. Adding a vertical interval of length two adds twice the length of the horizontal projection to the area. A horizontal extrusion increases this projection length by two. The mixed difference is therefore four, even for a point or a segment. Continuity gives a disk of simultaneous nonvanishing with positive real part.
3. [HorizontalDensity.lean](paperlib/HorizontalDensity.lean) proves analyticity and Fourier inversion for compactly supported densities at interior continuity points. [HorizontalRank.lean](paperlib/HorizontalRank.lean) uses three distinct radii to rule out a nonzero quadratic relation. [ScaleRange.lean](paperlib/ScaleRange.lean) shows that in the absence of three such values the projected intervals have constant length, including at the boundary.
4. [SquareProfile.lean](paperlib/SquareProfile.lean) gives the endpoint identities. [SquareTensor.lean](paperlib/SquareTensor.lean) and [SquareTiles.lean](paperlib/SquareTiles.lean) integrate the section formulas. [SquareProduct.lean](paperlib/SquareProduct.lean) combines the four resulting identities with [ThreeModes.lean](paperlib/ThreeModes.lean) and the prism test. [SquareScale.lean](paperlib/SquareScale.lean) and [ScaledSections.lean](paperlib/ScaledSections.lean) recover the constant scale.

For the selected split, [MeanThick.lean](paperlib/MeanThick.lean) proves [Proposition 12](../output/pdf/covariogram-dimension.pdf#page=12) for arbitrary nonempty fixed compact convex terms. In each family the odd mixed area of a section equals that of the fixed term. Translations and origin-symmetric additions do not affect it. Integrating forces the fixed term to have a centre, so recentering reduces to the preceding theorem. The pure case uses $M=N=\{0\}$. Proposition 9 on stability and the general classification in dimension six remain outside this verification.

**Homothetic sections with one affine coordinate.** In [Proposition 13](../output/pdf/covariogram-dimension.pdf#page=14), the two centrally symmetric planar bodies can be unrelated. The extreme points of a disk need no separate treatment. The [formal input](paperlib/MomentAxes.lean) uses one nonzero linear functional on the common plane. For each family, the value of the functional at the symmetry centre is affine in the horizontal variable. The two affine functions can differ. The section templates are already centred, and the scales may vanish. With the rank and quotient hypotheses of the chosen split, the [geometric theorem](paperlib/HomotheticSections.lean) returns the disjunction of the two constant-scale statements together with `ProductPair K L`.

1. [MomentAxes](paperlib/MomentAxes.lean) changes coordinates and independently rescales the two templates. [MomentFamily](paperlib/MomentFamily.lean) and [AffineCopies](paperlib/AffineCopies.lean) remove the linear parts by one shear and recover measurable profiles from their upper endpoints. [MomentCopies](paperlib/MomentCopies.lean) accounts for translations in both sums.
2. [MomentLift](paperlib/MomentLift.lean) adds one interval for each power of the height. [MomentPolynomial](paperlib/MomentPolynomial.lean) uses signed sums of volumes and the volume polynomial in PaperLib. [MomentEdges](paperlib/MomentEdges.lean) bounds the right difference quotient from below. [MomentKernel](paperlib/MomentKernel.lean) supplies the common array of coefficients, including the two axes and zero scales.
3. [MomentSections](paperlib/MomentSections.lean) integrates each homogeneous coefficient on the actual six-dimensional bodies. [MomentProducts](paperlib/MomentProducts.lean) verifies Cauchy products and uniqueness of coefficients. [MomentTest](paperlib/MomentTest.lean) obtains their equality from the covariograms.
4. [MomentSeries](paperlib/MomentSeries.lean) reads off the first possible discrepancy. [MomentBalance](paperlib/MomentBalance.lean) and [MomentRigidity](paperlib/MomentRigidity.lean) reduce the calculation to independence of four functions on a reflection-invariant set of horizontal frequencies. [MomentParseval](paperlib/MomentParseval.lean) and [MomentIndependence](paperlib/MomentIndependence.lean) prove it by evaluating at zero, applying Plancherel, and ruling out zero variance.
5. [MomentParity](paperlib/MomentParity.lean) proves simultaneous reflection identities for every order on one side. [MomentEndpoints](paperlib/MomentEndpoints.lean) sums the exponentials. [MomentPrism](paperlib/MomentPrism.lean) applies the triangular test, which makes the interval lengths constant. The [combined frontier](paperlib/HomotheticSections.lean) applies the exclusion to the very split in the boundary theorem.

The common affine coordinate theorem takes templates relative to their symmetry centres. For continuous scales, the horizontal argument below also proves the symmetry of the two templates on the selected split. The example of two positive wall integrals in Section 7.4 is a separate calculation on paper.

### Moving disks and gradient distributions

[Proposition 14](../output/pdf/covariogram-dimension.pdf#page=17) uses only $C^1$ data up to the boundary and strict concavity of $r+u\cdot c$ for all unit $u$ on one base. The Lean results below use the differential proof on [page 20](../output/pdf/covariogram-dimension.pdf#page=20). They start at the integral identity for each fixed vertical direction. They cover a stronger regularity regime.

The open bases in Lean are $D,E$. Integrals use their closures. Put $p_u=\nabla(r+u\cdot c)$ and $q_u=\nabla(s+u\cdot d)$. For compact sets $W,Z$ of horizontal covectors, [diskArea](paperlib/TransportDisks.lean) integrates $r(x)+s(y)$ over $x\in\overline D,\ y\in\overline E$ with $F(x)\in W,\ G(y)\in Z$. The tested equality takes $(F,G)=(-p_u,q_u)$ and $(p_{-u},q_u)$, reversing the sign of the second horizontal test coordinate from equation (11). The code uses a compact connected parameter space with continuous negation. The unit circle is the intended example.

1. [Charts](paperlib/TransportCharts.lean) requires continuous injective gradient charts on the closed base, invertible strict derivatives there and continuous negative definite differentials inside. [Cap](paperlib/TransportLevel.lean) specifies the radius, its strict supporting planes, its gradient and its symmetric negative definite Hessian. The relation $p_u+p_{-u}=2\nabla r$ is explicit. No affine coordinate of the centre is supplied.
2. [TransportDisks](paperlib/TransportDisks.lean) separates the first family using injectivity of the second charts and two values of the varying scale. [TransportAverages](paperlib/TransportAverages.lean) instead uses two compact sets with different conditional means in each direction. [TransportTests](paperlib/TransportTests.lean) then recovers the unweighted and radius-weighted integrals, including equality of the closed gradient images.
3. [TransportRigidity](paperlib/TransportRigidity.lean) constructs the matching maps and proves that they preserve the open base. [TransportJacobian](paperlib/TransportJacobian.lean) fixes the orientation. [TransportLocal](paperlib/TransportLocal.lean) uses change of variables on compact subsets to derive the Jacobian and radius identities pointwise.
4. [TransportPlane](paperlib/TransportPlane.lean) and [TransportLevel](paperlib/TransportLevel.lean) use a signed determinant and the intermediate value theorem to find a coincident pair of opposite directions at each point. [TransportMirror](paperlib/TransportMirror.lean), [TransportDifferential](paperlib/TransportDifferential.lean) and [TransportCentre](paperlib/TransportCentre.lean) differentiate the two maps at fixed directions and prove symmetry of the base. The directions themselves need not vary differentiably.
5. [TransportObstruction](paperlib/TransportObstruction.lean) applies this symmetry to the asymmetric projection of the six-dimensional split. With injective second charts and a varying second radius it produces compact sets violating the tested equality. With arbitrary continuous second charts it proves that equality forces a direction in which the conditional means collapse.

The calculation from surface area measures to the tested equality, construction of the gradient charts from physical disk sections, the $C^1$ proof of Lemma 15, the exclusion of persistently dependent measures in Lemma 16 and the extension to other templates are outside this verification. No Lean theorem here deduces Proposition 14 directly from equality of covariograms.

### Two horizontal moments with arbitrary translations

[Theorems 17 and 18](../output/pdf/covariogram-dimension.pdf#page=21) use two weights on the same base. The Lean results are in `Matheron.Fibre.Modes.Horizontal`. The main reduction `horizontal_frontier` starts with two bodies, equality of their covariograms, inequivalence and failure of a product. It selects a split admitting an adapted frame. Every homothetic description on that split with continuous nonnegative scales gives two centrally symmetric templates and a `PlanarCase` on at least one base. The fixed templates are only assumed compact, convex and full dimensional. The translation vector is quantified separately at each point. No dependence of the centres on the base is prescribed.

[HorizontalMean](paperlib/HorizontalMean.lean) uses a nonzero common direction to find a section of positive scale. The mean scale is positive by continuity and density of the interior. The odd mixed area of the mean fibre equals that of the template times the mean scale. [HorizontalModels](paperlib/HorizontalModels.lean) therefore derives symmetry from the two first-variation identities for the selected split. Translating each template to its centre leaves its scale unchanged.

The centred result `planar_alternative` also applies directly to any `AmbiguousSplit` with the two asymmetric projections, the stated kernels and injectivity on the common plane. Those coordinates already imply the ranks. No absence of constant sections is assumed.

1. [HorizontalArea](paperlib/HorizontalArea.lean) derives the three nonzero coefficients of the mixed area form from the normalized templates. [HorizontalLaw](paperlib/HorizontalLaw.lean) identifies the horizontal transform of the actual sum, and [HorizontalLink](paperlib/HorizontalLink.lean) compares it with the difference. Translations disappear at zero vertical frequency.
2. [HorizontalParity](paperlib/HorizontalParity.lean) applies alternating minors to the columns with weights $r^2,r,1$. When both scales vary, one column is proportional to its reflection in the sense of vanishing minors. The two identities in `TwoEven` are cross-multiplied, so complex zeros cause no division problem.
3. [HorizontalWidth](paperlib/HorizontalWidth.lean) proves concavity from the difference between extremal heights. [HorizontalReduction](paperlib/HorizontalReduction.lean) handles constant scales by translating the sections and detecting a product. Otherwise the conclusion supplies a specific `PlanarCase` with interior, asymmetry, concavity, variation and both parity identities. The alternative itself is a theorem with no planar rigidity assumption.
4. [HorizontalBarycentre](paperlib/HorizontalBarycentre.lean) differentiates at zero in every real direction. [HorizontalSeparation](paperlib/HorizontalSeparation.lean) excludes a separating line at the mean of either weight when the separation is strict somewhere in the interior. For two affine scales, `product_of_affine_scales` proves that one is constant and the pair is a product.
5. [HorizontalWindow](paperlib/HorizontalWindow.lean) proves continuity and the transform formula for a weighted overlap. [HorizontalLens](paperlib/HorizontalLens.lean) uses Fourier uniqueness to recover the following identity for **every** shift $v$ and $j=1,2$.

$$
\int_{D\cap(D+v)} r(x)^j\,dx
=\int_{D\cap(D+v)}r(x-v)^j\,dx.
$$

This is [equation (13), p. 23](../output/pdf/covariogram-dimension.pdf#page=23) for the two powers after translating the reflected copy. The same proof now works for a single prescribed power with its own parity hypothesis.

### Planar rigidity from the first moment

[Proposition 19, pp. 32–33](../output/pdf/covariogram-dimension.pdf#page=32) concerns a compact convex planar body $D$ with nonempty interior and a continuous real function $r$ on $D$. [FirstRatio](paperlib/LensReal.lean) requires, for every real linear functional $l$,

$$
\frac{\int_D r(x)e^{l(x)}\,dx}{\int_D e^{l(x)}\,dx}
=\frac{\int_D r(x)e^{-l(x)}\,dx}{\int_D e^{-l(x)}\,dx}.
$$

The denominators are positive. Analytic continuation along complex lines gives the cross-multiplied identity for that one moment. [Matching](paperlib/LensContacts.lean) finds a realization of **every** $v\in D-D$ as $x-y$ with $r(x)=r(y)$. For an overlap of positive area the integrand changes sign or vanishes. Compactness supplies the limiting contacts.

* [Triangle](paperlib/LensTriangle.lean). A unique realization pairs each vertex with the whole opposite edge. The lemma [MomentEven.slide](paperlib/LensSlide.lean) turns equality of the integrals on a fixed overlap into equality in concavity. Every interior chord parallel to an edge has constant trace. This works for all invertible affine images of the triangle and does not require bounded boundary slopes.
* [Elliptic levels](paperlib/LensRadial.lean). Equal values must give equal distances from a fixed point in a fixed Euclidean coordinate system. A radial function taking the same value at two distinct radii fails this hypothesis. The [geometric argument](paperlib/LensDistance.lean) uses two metric projections. [Reflection](paperlib/LensReflection.lean) then recovers symmetry of the function about the same point.
* [Contracting superlevels](paperlib/LensContract.lean). For a nonconstant profile, each intermediate closed superlevel must equal $o+a(D-o)$ with $0<a<1$, always about the same $o$. The [centred transform](paperlib/LensTilt.lean) yields a signed test at the first maximum of a quotient. [Fubini on the region under the graph](paperlib/LensLayers.lean) contradicts strict positivity on every intermediate slice. [Laplace uniqueness](paperlib/LensSymmetry.lean) recovers the base. This case allows a flat top. Neither of the last two proofs needs concavity.

[FirstRatio.rigidity](paperlib/LensRigidity.lean) combines the three results for a nonconstant concave scale. For a selected split with both balance identities and asymmetric projections, `product_of_profiles` allows arbitrary fixed templates. The version `product_of_centred_profiles` uses centred templates and needs no balance assumptions. Both require compatible coordinates and continuous scales. Each base and profile must meet one of the conditions, with independent choices. The six-dimensional reduction still obtains two moments on one side.

### Opposite faces in a convex level set

On [p. 27](../output/pdf/covariogram-dimension.pdf#page=27) let $T$ be the closure of the part of $D$ where $r\ne c$. [LensDeficit](paperlib/LensDeficit.lean) proves $T-D=D-T$ with the nonnegative weight $(c-r)^2$ from the two moments. At the maximum it uses $c-r$ and only the first moment. [LensCut](paperlib/LensCut.lean) confines the deviation contacts at the last height to the endpoints of the cut. [LensEdges](paperlib/LensEdges.lean) keeps the gap between these endpoints when taking differences. [LensMaximum](paperlib/LensMaximum.lean) proves equality of the lengths of two opposite faces contained in a convex level set of a continuous nonconstant profile with both ratios even. For concave profiles, `FirstRatio.maximum_faces` needs only the first ratio at the maximum. The theorem uses a coordinate independent of the normal, so the two projected spans are measured on the same scale.

### Opposite edges below the maximum

[Proposition 20, pp. 34–35](../output/pdf/covariogram-dimension.pdf#page=34) uses only the first real ratio and a continuous concave nonconstant profile. It has a geometric part and a separate analytic argument.

* **Long faces.** [CapSlide](paperlib/CapSlide.lean) compares three shifts with the same full-dimensional intersection. Integrating gives equality at the midpoint. Summation over a uniform mesh makes the difference of the endpoint readings constant, and the integral makes it zero. [LensCapGeometry](paperlib/LensCapGeometry.lean) and [CapPatch](paperlib/CapPatch.lean) apply this to nearby cuts. [CapTrace](paperlib/CapTrace.lean) includes the endpoints. [FirstRatio.long_face](paperlib/LensLongFace.lean) shows that a strictly longer face has constant trace below the maximum, with local dependence only on height near every relative interior point. The opposite face may be a point.
* **Polygons.** [FaceAxes](paperlib/FaceAxes.lean) converts equal spans into reflected faces. [PolygonCentre](paperlib/PolygonCentre.lean) uses local constancy on the punctured dual to obtain one global centre for a finite convex hull. [FirstRatio.polygon](paperlib/LensPolygon.lean) recovers the centre of both the base and the profile under strict concavity or the absence of a local band of constant parallel levels at submaximal boundary points. The audit expands the latter condition in terms of actual balls. The theorem `product_of_tested_profiles` permits these cases on either side of the six-dimensional split under the same coordinate, asymmetry and balance hypotheses as `product_of_profiles`.
* **Cancellation at the long face.** [LensStrip](paperlib/LensStrip.lean) gives a uniform band on each compact interval in the relative interior, in a continuous chart with one transverse line aimed at a point of higher value. The centred reading grows at least linearly there. [LensMoving](paperlib/LensMoving.lean) controls both moving endpoints for two independently varying heights. In [LensLobes](paperlib/LensLobes.lean), each inner translate meets a constant reading and each outer translate sees zero. The derivative terms integrate to zero, while the jump has mass $2q(h)\int\rho$.
* **Translated kernels.** [LensVariation](paperlib/LensVariation.lean) proves a metric-valued BV translation estimate. [LensJump](paperlib/LensJump.lean) moves one difference onto the BV kernel. The first-order contribution of the long face contradicts evenness when the end strips cancel. [LensPrimitive](paperlib/LensPrimitive.lean) and [LensKernel](paperlib/LensKernel.lean) derive the derivative formula by Fubini and dominated differentiation for a kernel given by an integrable density and two jumps.

**Remaining link.** The application of `cutKernel_obstruction` to the geometric problem remains on paper. In particular one must build the operator-valued pairing and the BV kernel from the moving interval endpoints, transfer parity to it, and verify the end conditions in that representation. The local strip and scalar integral identities above are proved separately. Lean does not yet prove the unrestricted polygon statement, the extension to countably many edges or the sharp reflected-distance bound in Proposition 21. The result on curved contacts in Theorem 18 still needs the boundary analysis of Sections 7.9–7.11.

### The six-dimensional polytope argument

The [manuscript, Section 8](../output/pdf/covariogram-dimension.pdf#page=37) gives two proofs of Theorem 22, via Theorems 23 and 26. The files below check separate steps in the namespace `Matheron.Slice`.

* [SliceSummand](paperlib/SliceSummand.lean) proves that a compact convex summand whose rank exceeds both dimensions of a product inherits a nontrivial idempotent mixing map. The corollaries `unique_four` and `unique_five` use the lower-dimensional classifications when a rank-four summand admits no such map.
* [SlicePlane](paperlib/SlicePlane.lean) proves `vertical_factor`. Given the split of the common plane and the two rank lower bounds from the asymmetric projections, the reflected part of the large summand has directions in that plane. [Reassignment](paperlib/Reassignment.lean) already handles transfer of a centred summand with the required ranks.
* [SliceSegment](paperlib/SliceSegment.lean) proves `product_of_central_segments` directly for the six-dimensional covariogram. It assumes that all restrictions over nontrivial segments inside the projected interior have centres. It derives equality of section areas after addition of a unit disk, propagates the lower bound to the boundary by closed superlevel sets, and invokes the interior minimum theorem. No continuity at the boundary or nondegeneracy of boundary sections is assumed.
* [SliceFirst](paperlib/SliceFirst.lean) proves the product, common factor and reflection identities for the first differing coefficient of formal power series. In `first_reflection` the second and fourth series include the substitution of the negative parameter.
* [SliceQuadratic](paperlib/SliceQuadratic.lean) proves `corner_denominator` over the reals. After removal of the limiting constant, a nonzero analytic even or odd quotient with linear numerator and quadratic denominator of positive leading coefficient forces the denominator to be even with positive constant term. The identity includes any real roots. This argument also handles a double root at zero.
* [SliceRank](paperlib/SliceRank.lean) proves the displayed determinant and its global analytic alternative for positive weights and analytic ratios. No vanishing assumption for actual covariograms is derived.

**Polygonal projections.** The following files use the namespace `Matheron.Edge`. Their statements concern intermediate quantities in [Sections 8.8–8.10](../output/pdf/covariogram-dimension.pdf#page=48).

* [EdgePolynomial](paperlib/EdgePolynomial.lean) checks the two-row cancellation test, equality of the finite limits of a real rational function at the two ends of a line, and the resulting reciprocity of the facet ratios.
* [ChordJump](paperlib/ChordJump.lean) proves `constant_reading`. If both jump transforms have an extremal atom with remainders decaying faster than every reciprocal polynomial and the displayed polynomial relations hold, the facet transforms are proportional.
* [EdgePole](paperlib/EdgePole.lean) detects a genuine pole of an equal-degree, nonconstant complex rational function. It handles shared zeros by cancelling the polynomial gcd and continuing the equality by density.
* [ChordMass](paperlib/ChordMass.lean) and [ChordVolume](paperlib/ChordVolume.lean) prove the strict mass comparison and the upper bound from concavity of the fifth root of a section volume.
* [ChordZero](paperlib/ChordZero.lean) proves `opposite_zeros` and `obstruction`. The latter derives the strict three-section inequality from the two sequences of polynomial identities, a uniform Cauchy root bound, joint limits, the projected measure representation, accumulation at the initial atom, concavity and the jump limit. [HexagonBound](paperlib/HexagonBound.lean) proves the conflicting inequality from the four numerical bounds on [page 55](../output/pdf/covariogram-dimension.pdf#page=55).
* [EdgeQuadratic](paperlib/EdgeQuadratic.lean) proves `moving_chords`. If the weighted exponential integral vanishes on a neighbourhood of chords with distinct endpoint slopes, the two weights on the central chord add to zero. The weight is written in the basis obtained by applying the operator $\partial_s+c$ to $1,s,s^2$, with $c\ne0$. This is a separate argument for a global quadratic.
* [ExpSlopes](paperlib/ExpSlopes.lean) proves `separate_slopes` by differentiating a finite exponential sum and removing one polynomial coefficient at a time. [KnotTrace](paperlib/KnotTrace.lean) extends the identity from a set with an accumulation point and proves `trace_degree`. Given the grouped coefficients at two opposite frequencies, the endpoint trace has degree no larger than the two remainders. In [Theorems 30 and 31](../output/pdf/covariogram-dimension.pdf#page=56) those bounds are zero and one, respectively.
* [ChordPlateau](paperlib/ChordPlateau.lean) proves `Strip.support` and `Strip.unique`. For convex and concave endpoints, all nontrivial strips on which the endpoints have the same slope share the same two lines.

**Two polygonal projections.** These files use the namespace `Matheron.Corner`. Their hypotheses are intermediate steps of [Theorem 32](../output/pdf/covariogram-dimension.pdf#page=60) and [Proposition 33](../output/pdf/covariogram-dimension.pdf#page=71).

* [CornerSigns](paperlib/CornerSigns.lean) proves `paired_limit` in the reciprocal tilt parameter. At a zero of a differentiable factor the first-order contributions from opposite signs cancel if the other factors have the same limit. The lemma `excludes_test` rules out a strict lower bound on a finite real linear test of quantities tending to zero.
* [CornerBranches](paperlib/CornerBranches.lean) proves `branch_bound`. For any finite subset of zero branches, the discrepancy between the sums of logarithms in two normalized directions is bounded by the initial logarithm, independently of the selected indices. Passage to the entire products and the identification of their growth remain on paper.
* [CornerMixed](paperlib/CornerMixed.lean) proves `paired_error` for four products with specified first-order coefficients and remainders. The bound scales as the product of the two marginal excesses. The lemma `mixed_gap` deduces the strict inequality with margin $\gamma(1-\gamma)/4$ from the normalized mixed limit and the two marginal estimates.

**Mixed differences and opposite endpoints.** The next four files concern [Theorem 34 and Lemma 35](../output/pdf/covariogram-dimension.pdf#page=72) and [Theorem 36](../output/pdf/covariogram-dimension.pdf#page=79). All use `Matheron.Corner`.

* [RootSector](paperlib/RootSector.lean) proves `root_sector`. For a finite list of complex numbers in real coordinates, each small or in the specified double sector, it bounds the real and imaginary parts of the shifted negative second Newton sum. The analytic exclusion of roots from the complementary region is a hypothesis.
* [ArcPair](paperlib/ArcPair.lean) proves `two_classes` for two real evaluations indexed by tests with arbitrary labels. Given the off-diagonal identity, both coordinates nonzero somewhere and two distinct active labels, their slopes are opposite and every other label vanishes. The lemma `negative_line` handles nonnegative atoms on the line of negative slope.
* [CosineEscape](paperlib/CosineEscape.lean) proves `cosine_mean` and `cosine_escape`. For any real sequence within $\pi$ of $j\pi$ and a measure of infinite mass carried by $0<v$ with $\pi v\le1/4$, the integrals of $1-\cos(r_jv)$ are unbounded. The proof uses a telescoping sine sum and Fatou's lemma. Apply it to the reflected endpoint depth, inserting $r_0=0$.
* [EndWeights](paperlib/EndWeights.lean) proves `weighted_products` from the determinant and reflected product identities. The lemma `remove_weights` compares the weighted volumes and their squares to identify both positive weights.

The construction of the mixed distribution, its uniform Fourier estimate, the testing of two arcs, and the endpoint asymptotics are on paper. In particular Theorems 34 and 36 and Corollary 37 have no end-to-end formalization.

For Theorem 38, the following lemmas are in the namespace `Matheron.Contact`.

* [ContactZeros](paperlib/ContactZeros.lean) proves `cluster_obstruction`. On an injective interval of slopes, persistent rescaled zeros in arbitrarily tight groups of more than $d$ frequencies contradict the degree bound $d$ and nonvanishing on some point of each open interval. The lemma `no_zero_rectangle` rules out a vanishing product on two infinite sets of slopes when each polynomial is nonzero and the degrees on one side are bounded.
* [ContactGrid](paperlib/ContactGrid.lean) proves `separate`. At a fixed real frequency, assume the polynomial factorization, a nonzero reference column repeated at enough interpolation nodes, and agreement in two columns on infinitely many row slopes. Lagrange interpolation gives the unnormalized determinant identity. The lemma `axis` gives the scalar cancellation used for each diagonal entry of the covariance matrix.
* [ContactPhase](paperlib/ContactPhase.lean) proves `phase_pos` and `no_opposite`. When each pair of normalized complex transforms tends to a common nonzero value and the real masses are eventually positive, the two ratios cannot cancel. The ratios need no uniform lower bound.

The contact limits, construction of the analytic graphs, radial zero classification, countability of shapes, application of the planar cross covariogram theorem and construction of the endpoint measures remain on paper. Theorem 38 has no end-to-end Lean proof.

Theorem 39, Corollary 40 and Propositions 41, 43 and 44 are paper arguments. In particular there is no formal construction here of the dense contact set, the affine approximations on caps, the complex root estimates with displaced lines, the continuation from complex transverse parameters or the formula for the joint distribution of slopes.

For Proposition 42, [ContactHarmonics](paperlib/ContactHarmonics.lean) proves three steps in `Matheron.Contact`. The lemma `dilation_gap` separates a modulus continuous at zero from its composition with a strict contraction when it differs from its value at zero somewhere on the positive half-line. The lemma `harmonic_alternative` uses the constant and multiplied first-harmonic identities to select a single branch over the whole frequency space by real analyticity. For nonzero top weight the top spectra agree, with bottom agreement when its weight is nonzero, or the two opposite weighted spectra agree. The lemma `balanced_weights` takes this last identity, the squared volumes at zero frequency and the volume identity at zero displacement as inputs. It proves equality of weights, volumes and spectra. The chord limits, the derivation of the coefficient identities, Fourier inversion for these sections and the geometric conclusion still require a formal proof.

[TangentProfiles](paperlib/TangentProfiles.lean) covers three deductions in the proof of Theorem 45 and Lemma 46. In the namespace `Matheron.Contact`, `follow_zero` shows that a continuous path of simple product zeros stays in the same factor on a connected parameter set. The lemma `contraction_bound` iterates the one-sided estimate for the square root of the modulus up to a putative common zero. The lemma `resonance_separation` separates the squared moduli of the quadratic terms given a positive second moment. Constructing the path by Rouché's theorem, proving the estimates, constructing the moment limit, the Plancherel argument and the selection in Theorem 47 remain on paper.

Two steps of Theorem 48 are in [TangentProfiles](paperlib/TangentProfiles.lean). `Matheron.Contact.cap_concavity` assumes convex planar slices containing the vertical ray at horizontal coordinate zero, interval descriptions and integrability of the lengths. It proves concavity of the integrated length on positive depths. `Matheron.Contact.cap_nonvanishing` assumes the curvature integral is defined, its measure is supported on nonnegative depths, and the initial mass is positive. It excludes a zero of that expression at every nonzero complex argument with nonnegative real part. The axiom check for all five named results in this file reported only `propext`, `Classical.choice` and `Quot.sound`.

The rescaled limits, construction of the common vertical ray, curvature representation, Fourier estimates, full essential supports and application of the Titchmarsh theorem are outside this check. Lemma 49, Theorem 50 and Corollary 51 on radial bands and the Cantor example remain paper proofs. The targeted checks do not replace a full audit of all modules.

Three estimates in [TangentProfiles](paperlib/TangentProfiles.lean) enter Theorem 52.

- `Matheron.Contact.energy_blocks` takes a finite measure $m$ and a measurable $d$ with $0<d\le1$ almost everywhere and integrable $\log d$. It proves $\sum_{i\ge0}2^i m\{d\le \exp(-2^i/16)\}<\infty$. The intended application takes $d$ to be angular distance on the product of two restricted measures. The construction of those measures remains on paper.
- `Matheron.Contact.slope_block` assumes a nondecreasing sequence with $m_{i+1}-m_i\le a m_{i+1}$ for $i<k$, $a\ge0$ and $ka\le1/2$. It gives $m_k\le(1+2ka)m_0$.
- `Matheron.Contact.dyadic_count` assumes a nonnegative nondecreasing function $N$, $T>0$ and summable nonnegative errors $e_i$ with $N(2^{i+1}T)\le(1+e_i)N(2^i T)$. It gives $N(x)\le \exp(\sum_i e_i)N(T)$ for every real $x$.

All eight inspected declarations in TangentProfiles depend only on `propext`, `Classical.choice` and `Quot.sound`. The choice of directions, the exclusion of zeros on a short band, the potential estimates and the deduction of these recurrences for the actual Jensen means remain paper arguments. Theorem 52 and Corollary 55 have no end-to-end Lean proof here.

Three further lemmas concern Theorem 56.

- `Matheron.Contact.crossing_budget` assumes each upward crossing between two specified times is assigned to a group. If the count starts below $N$ and ends at or above $2N$, at least $N$ indices are assigned, allowing repetitions. The counts need not increase monotonically.
- `Matheron.Contact.aligned_block` finds a full block of a fixed grid on one side of a comparison count in an interval of length at least four block sizes. For size one a single index suffices.
- `Matheron.Contact.potential_gap` sums inequalities between consecutive differences of two sequences. For a block of length $m$ and a uniform gap $d$ the endpoint differences are separated by at least $md$.

For the earlier geometric criteria, the construction of the jump measures, the geometric identification of the grouped coefficients, and the compactness and algebraic-curve arguments remain on paper. The formalization does not construct the limiting excess measure or prove the radial zero classification, the localized stationary phase argument or the geometric mixed limit. Theorems 30–32 and Proposition 33 are not end-to-end Lean theorems.

The deduction of equality on segments from the quotient, the degenerate edge analysis in Theorem 27, moment representations, endpoint estimates, conic argument and Gaussian localization remain on paper. In particular these files do not establish an unconditional Lean classification in dimension six.

### The conditional classification in dimension six

The target of [Corollary 59](../output/pdf/covariogram-dimension.pdf#page=134) is an equivalence for arbitrary convex bodies in $\mathbb R^6$. In [SelectedSix](paperlib/SelectedSix.lean), `SixProducts` uses one linear coordinate change, independent translations and two asymmetric bodies. The smaller factor comes first. The dimensions are $2+4$ or $3+3$, and either factor may be reflected.

* `SixProducts.ambiguity` proves that every such pair has the same covariogram and is inequivalent.
* For a given ambiguous pair, `sixProducts_iff_splits` proves that this description is equivalent to a nontrivial splitting of $K-K$.
* `selected_six_exception` shows that any failure supplies a common direction plane, the same two entire factors throughout and a single subsequence for their real growth rates. The selection is preserved in [MinkowskiSplit](paperlib/MinkowskiSplit.lean) and [SixFrontier](paperlib/SixFrontier.lean). Recentering at a point of the corresponding summand makes the growth rate zero on its orthogonal complement.

**Counting.** [ZeroBlocks](paperlib/ZeroBlocks.lean) extracts a full block of consecutive one-based indices from upward crossings, even when counts can decrease. The endpoints of a block in $[N,2N-1]$ have combined pole mass at most $4N$. [BlockCost](paperlib/BlockCost.lean) proves almost-everywhere boundedness of the counts from `ComparisonControl`. This hypothesis requires a uniform starting bound, coverage of each increase, at most $c(j+1)$ comparisons per level and a common measurable majorant for the two endpoint comparisons. For every pole its integral in the direction variable is at most $C(j+1)^3 e^{-\rho j}$ with $\rho>0$. No measurable choice of comparison time is required.

**Potentials.** [TruncatedKernel](paperlib/TruncatedKernel.lean) controls changes of centre and radius. [PolePotential](paperlib/PolePotential.lean) defines the potential at integer time $n$ by integrating
$$
\log\max\{\varepsilon e^{-n}, |z-w|\}-\tfrac12\log(1+|w|^2)
$$
against a measure of mass $k$ and adding a constant depending on $k$. The kernel at infinity is zero. The first difference above the threshold determines the count when the differences are ordered and eventually exceed the threshold. Only the slope probability must vanish on singletons. Pole measures may have atoms. The proof removes their countably many exceptional locations before using dominated convergence. In particular it never infers absence of a pole from Lean's convention for $\log 0$. The lemma `finite_radial` assumes integrability of each untruncated kernel on almost every line with infinitely many zeros. It deduces that almost every line has finitely many zeros, subject to the stated comparison and ordering hypotheses.

**Polynomial dependence.** [FiniteRays](paperlib/FiniteRays.lean) applies the order-one Hadamard product on a normalized shifted line. Conjugation makes the residual exponential slope real. A shift bound and the averaged growth rates on the two opposite rays force this slope to vanish. [SlopePolynomial](paperlib/SlopePolynomial.lean) uses isolated zeros of the analytic functions of slope to obtain a common degree at a fixed shift, including the missing vertical direction. [HorizontalJets](paperlib/HorizontalJets.lean) then uses the real slice to obtain one degree for all shifts. The Taylor coefficients are analytic functions of the shift.

**Uniformity over times.** [AngularDates](paperlib/AngularDates.lean) bounds the sum of *all* drops $f(i)-f(i+w)$ for a decreasing sequence bounded below. Only the first and last $w$ terms survive telescoping. For the clipped log mass with $w=40d$, a five percent relative drop costs at least $\log(20/19)$. If $M\ge1$ bounds the outer mass, the number of such dates is at most
$$800d\big(\log M+\log 2+d/4\big).$$
The argument includes a separate bound for the nested small balls. For the long groups, `long_union_exp` controls the entire union of starting points by one outer ball whenever the witnesses satisfy $d\ge1$ and $n\ge30d$.

[AngularCover](paperlib/AngularCover.lean) uses real slope intervals of width $e^{-n+d-1/2}$ at a fixed time. The theorem `short_cost` gives the bound $C(M)(1+d)^2 e^{-d/5}$ in (98) from the chart, individual ball bounds and a late-time implication on nested masses. [AngularCells](paperlib/AngularCells.lean) identifies the potentials of two samples with the same constants and measures at their respective real times. The theorem `controlled_level` supplies the per-level majorant in `ComparisonControl` given an exceptional set, its mass bound, the two distance tests and a scalar budget. The set must be jointly measurable. The comparison directions need not be measurably selected. The mass-drop test is for the original length measure. Restriction to the selected set and normalization to a probability come afterwards.

[AngularGeometry](paperlib/AngularGeometry.lean) proves the late-time implication directly from failure of the long-cell test. Hence `short_cells` proves (98) from the chart and individual radius bounds. In [AngularGroup](paperlib/AngularGroup.lean), long cells of a common logarithmic mass level have a last time $n_*$ when $d\ge4$ and the small-ball test holds. Every time in the group satisfies $n_*-3d_*\le n\le n_*$. The estimate (99) allows the witnessing time to depend on the starting point.

**One centre for the entire window.** [AngularAnchor](paperlib/AngularAnchor.lean) first proves a covering lemma. Suppose $\mu(A)\ge M/2>0$, the slope coordinate of $A$ lies in an interval of radius $R>0$ and slope distance dominates angular distance. Some $y\in A$ satisfies $\mu(B(y,R/U))\ge M/(32U^2)$ for every $U\ge1$. At multiplier $2^n$ the excluded points are tested at radius $R/2^{n+1}$. Their mass is at most $5M/(32\cdot 2^n)$, so the union costs at most $5M/16$.

For a long cell let $M=\mu(B(x,e^{-n+10d}))$, with nonnegative logarithmic level. The theorem `long_anchor` requires $d\ge4$, $\mu(X)\le e^{4d}$, a chart with distance distortion between one and two on $F$, and loss of at most $M/4$ outside $F$ in the outer ball. It selects a single $y\in F$ within slope distance $4e^{-n+2d}$ of $x$. Whenever
$
|t-n|\le4d,\quad r>0,\quad r\ell=e^{-t},\qquad
\mu(B(y,r))\le\ell\le\mu(\overline B(y,r)),
$
the following bounds hold for every $U\ge2$.
$
\mu(B(y,Ur))\le U\ell,\qquad
\mu(B(y,r/U))\ge\frac{\ell}{32U^2}.
$
These imply both eighth-power tests of the manuscript for $K_0\ge1$, since $U^6\ge64$. The existence of such radii, the hypotheses on $F$ for the original projections and the short-cell selection still need to be established in the application.

**Geometric subcases.** [SplitExcess](paperlib/SplitExcess.lean) applies concavity of the square root of section area. Either the difference body splits, or there is a fixed point towards which contracting every section by a fraction $t$ gives an area at least $c+\varepsilon t$. Here $c>0$ is a common lower bound for the areas after adding the same compact convex set. To recover the unthickened excess of the two-scale argument take the Lean parameter `T` to be the singleton $\{0\}$ and $c$ the area of the reference shape called $T$ in the manuscript. [TiltExcess](paperlib/TiltExcess.lean) integrates this inequality on the projected base. The map $x\mapsto(1-1/s)x+y/s$ has Jacobian at least $1/4$ for $s\ge2$. The loss in the exponential weight is bounded independently of $s$. Thus the tilted mean excess is at least $b/s$ for some $b>0$, provided the excess is given by an integrable function of the projected point.

[TwoScales](paperlib/TwoScales.lean) proves rationality by interpolation given the contact identities in `scale_ratio`. If an even rational function $R$ has a denominator without real zeros and tends to one, then $s(R(s)-1)\to0$. This last limit suffices. In the manuscript the correct quotient is $k_1^2H_1/(k_2^2H_2)$ with $k_i=(1+\lambda_i)^{-1}$. Both normalized transforms include division by the same positive base transform. If the interpolation gives the inverse ratio, positivity supplies the nonvanishing needed to invert it. The theorem `Boundary.split_of_two_scales` proves `Splits (K-K)` from the section hypotheses, the even rational quotient, convergence of both normalized means to $c$ and the mixed area identities. It does not derive those identities from the horizontal expansions.

**Two scales on actual sections.** [ProjectedExcess](paperlib/ProjectedExcess.lean) proves that the projection has interior and the section areas are upper semicontinuous and integrable. Write $U$ for one section and $T$ for a fixed convex template of positive area. Assume each $U$ contains a translate of $T$. For $0<b<a\le1$ put $F(k)=k^2 |U+((1-k)/k)T|$. [ScaleGap](paperlib/ScaleGap.lean) proves
$$
F(a)-F(b)\ge(a-b)^2(|U|-|T|).
$$
Indeed, the difference between the two sides equals
$$
2(a-b)\bigl[b(|U|-V(U,T))+(1-a)(V(U,T)-|T|)\bigr].
$$
Both terms are nonnegative by translation invariance and monotonicity of mixed area. [SectionScales](paperlib/SectionScales.lean) integrates this inequality without choosing the translating vectors measurably.

[FaceTilt](paperlib/FaceTilt.lean) gives convergence to the minimum of a density when its superlevel sets above the minimum are compact and the entire supporting face attains that minimum. If the fibres over this face are translates of $T$, both normalized means tend to $|T|$. They are bounded below by $|T|$ at every real parameter. Thus [ContactScales](paperlib/ContactScales.lean) proves `split_of_scale_contacts` from inclusion, the face condition, the finite interpolation identities in either order and the cross identity for the two means. The supporting face may be a single point. The interpolation hypotheses still contain the rationality input. With nonvanishing means one can encode a known rational quotient using a single interpolation node. Deriving these identities from the selected Fourier factors remains a separate step.

**A common frequency.** Let $\rho$ be an s-finite positive measure supported on $[0,1]$ with $\rho([0,1))>0$ and $\int(1-a)\,d\rho(a)<\infty$. [ChordDensity](paperlib/ChordDensity.lean) treats the even profile
$$
p(s)=c+\int(1-\max\{|s|,a\})\,d\rho(a),\qquad |s|\le1.
$$
For $Z(t)=2\int_0^1\cos(ts)p(s)\,ds$ and $t\ne0$, Lean proves
$$
t^2 Z(t)=2ct\sin t+2\int(\cos(ta)-\cos t)\,d\rho(a).
$$
Keeping the cosine difference inside the integral allows infinite total mass. [ChordFrequency](paperlib/ChordFrequency.lean) evaluates this identity at $j\pi$ without dividing by the sine. Alternating weak signs, nonvanishing at $\pi$ and continuity give a root $t>\pi$ in $[j\pi,(j+1)\pi]$ for each $j\ge1$. The Lean statement retains the weaker bound $|t-j\pi|\le\pi$ used in the next step. The theorem `common_chord_frequency` then uses [CommonFrequency](paperlib/CommonFrequency.lean) to find one such zero at which both comparison transforms are nonzero. The profile representation for the projected area, the limiting measures, the two cosine estimates and the assignment of zeros still require geometric proofs.

**Remaining hypotheses.** The conclusion of `classification_six_of_horizontal` has the desired quantifiers and two additional proof arguments.

1. `localProof` must establish `AngularInput` separately for both selected factors after recentering. At each sufficiently small real shift, `SparseFiniteRays` says that in every spanning chart at most countably many slopes representing real directions have finitely many radial zeros. The required implication leads from this case to `RadialData`. Since `RadialData.not_sparse` rules out the case, this obligation is logically equivalent to excluding it. The even case of Theorem 36 and the construction of the projective measures, comparison directions and angular bounds in Theorem 56 remain to be verified for the actual factors. In particular, the generic comparison samples are not identified with a specific family of Jensen means by the current proof.
2. `geometry` must turn the two uniform expansions for those same functions into `Splits (K-K)`. This is the geometric argument of Theorem 39. The earlier product transfer applies once the splitting is given. The subcases above do not exhaust the possible pairs of contact families, in particular the case of two common shapes.

**Verification on 14 December 2026.** Lean 4.36.0 checked all 391 modules listed in [verify.sh](paperlib/verify.sh) and the separate [SurfaceAudit](paperlib/SurfaceAudit.lean). The [audit output](../verification/axioms.txt) covers 2,927 distinct declarations. All reported dependencies are among `propext`, `Classical.choice` and `Quot.sound`. The audit is more recent than Section 9 of the preprint. The forward implication of Corollary 59 remains conditional.

### Objects and quantifiers

[Bodies.lean](Bodies.lean) defines `covariogram K x` by the ambient Lebesgue volume of $\{y:y\in K,\ y-x\in K\}$. This is an equality of functions on the entire space. The volume is an extended nonnegative real. Each overlap of a body is compact and thus has finite volume. `Equivalent K L` allows one fixed translation of $K$ or of $-K$ for the whole set. General rotations do not count as equivalences.

[Sharpness.lean](Sharpness.lean) uses the Hilbert product of the Euclidean spaces of dimensions 2 and $d+2$. Its measure is the canonical Borel volume, and its squared norm is the sum of the two squared component norms. A partial reflection followed by a translation sends one overlap onto the other. The factors are balls of radius $R=c/\sqrt2$ cut by a half-space at distance 1 from the origin. Two antipodal points force any centre of symmetry to be zero. The cut then contradicts central symmetry. The shifted inball has radius $(R+1)/2$, and the opposite support planes bound all other inscribed balls. The examples are the paper’s products after dilation, with $\varepsilon=1-1/R$.

### The bridge between the analytic and geometric arguments

[Reduction.lean](Reduction.lean) states `AnalyticBridge` as a proposition. No axiom or placeholder asserts it. For a fixed pair with equal covariograms it asks for two finite Borel measures satisfying both of the following requirements. The core treats these measures abstractly.

1. `StrictTests` requires the two strict support integrals used for inequivalent bodies of equal volume. The paper derives them from the first inequality of Minkowski and its equality case.
2. `BoundaryMoments` requires both odd-test identities with a common even correction at every pair of centres. It also requires normalized differentiable potentials with gradients in the recentered body and pointwise convergence on the sphere. The measures must stay fixed as the centres vary. The correction need not stay fixed.

To recover the even part, fix one centre at zero and move the other to $tv$. For every odd $\psi$, the term linear in $t$ in the first identity is the difference of the integrals of $\psi(u)\langle u,v\rangle$. The correction lies between minus the width and zero, independently of $t$. Consequently that difference vanishes. Summing over the coordinates of an orthonormal basis recovers all even tests on the unit sphere.

### Where the limits enter

[Scaling.lean](Scaling.lean) derives the second input from `FactorData`. The two potentials have gradients in the corresponding bodies and differ from their log Laplace transforms by the same even function. In the paper's notation the potential with gradient in $K$ is $\zeta_L$. For every centre $c$, `ExitTests` assumes the limiting integral against every odd test after subtracting $\langle c,u\rangle$. It includes the conclusion of the boundary-layer calculation. It does not merely assert a pointwise exit rule.

The scaling identity and equicontinuity follow from differentiation and the segment estimate. Arzelà–Ascoli on the unit sphere gives a subsequence for one body. The cap estimates in [Laplace.lean](Laplace.lean) give the limit of the logarithmic terms, so the common correction converges along that same subsequence for both bodies. Dominated convergence identifies the two limiting integrals. The product identity in [Transforms.lean](Transforms.lean) is a starting point for the factorization. The gradient bounds and `ExitTests` are now consequences of earlier inputs, detailed below.

From these inputs Lean proves the directional estimate along line segments using the mean value theorem. The common width gives the same multiplier for both bodies. [Profiles.lean](Profiles.lean) uses dominated convergence on the powers of $\tau^2$ to localize odd tests at the two extreme levels. Varying the test centre while keeping $\tau$ fixed gives the interpolation obstruction in [MixedDirections.lean](paperlib/MixedDirections.lean). [Contact.lean](Contact.lean) derives all four contacts, the squared-width bound and the strict diameter inequality. The proof does not assume the contact conclusion in the bridge.

[Criterion.lean](paperlib/Criterion.lean) constructs `AnalyticBridge` for every pair of bodies in dimension at least two. The proof fixes the two surface area measures, derives the strict tests from Minkowski's inequality and constructs the moments from the fields. In particular this implication can be reused independently of the diameter bound.

### What the Fourier and boundary hypotheses say

[Shifts.lean](Shifts.lean) works with the logarithms $A,B$ of the factors at zero frequency. On the $K$ side the potential is $A-B$, with gradient in $L$. The other potential is $A-B(-\cdot)$, with gradient in $K$. Their common correction is $-B(x)-B(-x)$. For the shifted inverse transforms $p_w$ and $q_x$, the weighted quadratic identity and $p_0=1$ bound the quadratic integral for $p_{tv}$ by $H^2 Z_K(x)$, where $H=\exp(t h_L(v))$ and $t\ge0$. Integrating $2Hp_{tv}\le p_{tv}^2+H^2$ bounds the first moment by $H Z_K(x)$. The right derivative of its logarithm at zero gives the support bound in every direction. Projection onto the closed convex body then proves membership. The same proof applies with the bodies exchanged.

[Radial.lean](Radial.lean) needs only smooth bumps $b$ centred at $1/2$ with outer radius less than $1/2$. For each fixed bump and odd test $\psi$, `SmoothTests` assumes that
$$
\int \psi(u)\int_0^1 b(r)\langle D(tru),u\rangle\,dr\,dS_M(u)
\longrightarrow \left(\int_0^1 b(r)\,dr\right)\int \psi h_N\,dS_N
$$
as $t\to+\infty$, where $D=\nabla\zeta_M$ takes values in $N$. Lean constructs bumps with mass arbitrarily close to one. The error in the radial primitive is at most $R(1-\int b)$ if $\|D\|\le R$. One fixes the bump before taking the limit, so uniform convergence over the bumps is unnecessary. The constant radial weight follows by integration along a radius. The known even part of the measures then allows every centre, since $\psi(u)\langle c,u\rangle$ is even.

[Boundary.lean](Boundary.lean) combines the real shifted identities and both smooth limits for the same factors. The theorem `factors_of_inputs` derives `FactorData` from these inputs and the even tests.

## Canonical surface measures on Lean 4.36

[The extension](paperlib/Minkowski.lean) compiles the same lower-bound source files with Lean 4.36.0, mathlib v4.36.0, [TauCeti v4.36.0](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) and [PaperLib v4.36.0](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Geometry/Convex/MixedVolume). It specializes to $\mathbb R^n$ for $n\ge2$. The extension recompiles [Sharpness.lean](Sharpness.lean) and [Threshold.lean](Threshold.lean). The orthonormal basis isometry in [SharpCriterion.lean](paperlib/SharpCriterion.lean) preserves overlap volume, inradius, diameter and both kinds of equivalence. Consequently the set of attainable ratios in the product model equals the one used in the lower bound.

For a body $K$, `Surface.surface` pushes PaperLib's measure `areaMeasure (n - 1) K` from the unit sphere into the ambient space. The mixed integral formula identifies $n^{-1}\int h_B\,dS_A$ with the first mixed volume of $A$ and $B$. For equal volumes, Minkowski's inequality makes this at least the volume of $B$. Its equality case forces a translation. Applying this twice with $A=L$ and $B=K,-K$ proves `Surface.strictTests` without any analytic bridge assumption. Translation invariance handles every choice of centre.

[Even.lean](paperlib/Even.lean) uses the derivative of the volume of a translated overlap at zero, Cauchy's projection formula and injectivity of the cosine transform on even measures. This gives the equality of even tests directly from the covariogram. In particular, if $K$ is centrally symmetric about $c$, the test $h_{K-c}$ is even. The first strict comparison excludes inequivalence. In this case a point reflection is also a translation of $K$. The result is classical. See [Bianchi, 2005](https://people.dimai.unifi.it/bianchi/lavori/bozze_bianchi_matheron_conje_JLMS.pdf#page=3).

[Spectral.lean](paperlib/Spectral.lean) gives the Fourier version. With mathlib's sign convention, the functions of frequency and tilt represent $\alpha(2\pi\xi+i x)$ and $\beta(2\pi\xi+i x)$ in the paper. At shift zero the inverse is represented by the indicator on its body. `FourierPair` requires supported real square-integrable inverse transforms with the factor formulas for **every** shift, tilt and frequency. The unshifted product identity alone does not provide these families. Evaluating at zero frequency gives the first moments. Hermitian symmetry of the second factor gives equal moduli after interchanging shift and tilt. Plancherel on $L^1\cap L^2$ yields the weighted quadratic identity.

| Theorem in `Matheron.Surface` | Inputs beyond full dimension, equal covariograms and the diameter bound |
|---|---|
| `uniqueness_of_moments` | `BoundaryMoments` at all centres for the two specified area measures |
| `uniqueness_of_factors` | `FactorData` for exactly those measures |
| `uniqueness_of_inputs` | `BoundaryInputs` with the real shifted identities and smooth limits |
| `uniqueness_of_fourier` | `FourierPair` and both `SmoothTests` for the derivatives of those same log factors |
| `uniqueness_of_layers` | `CompactFactors` on an auxiliary body and `LayerLimits` in both orders for the two specified log factors |
| `uniqueness_of_canonical` | `Coherent` for the two uncorrected products, `PaleyWiener` and `LayerLimits` for the corrected factors in both orders |
| `uniqueness_of_coefficients` | `Interpolates` for two formal series, `PaleyWiener` and `LayerLimits` for the assembled factors in both orders |
| `uniqueness_of_regular_moments` | `RegularMoments`, `PaleyWiener` and `LayerLimits` for the resulting canonical interpolants in both orders |
| `uniqueness_of_local_models` | `LocalCommonModels`, `PaleyWiener` and `LayerLimits` for the resulting canonical interpolants in both orders |
| `uniqueness_of_inversion_and_layers` | `PaleyWiener` and `LayerLimits` in both orders for every pair of canonical interpolants |
| `uniqueness_of_layer_limits` | `LayerLimits` in both orders for every pair of canonical interpolants |
| `uniqueness_of_boundary_estimates` | `BoundaryEstimates` in both orders for the fields of each `PhysicalPair` |
| `uniqueness` | None |

The intermediate implications isolate sufficient inputs for the same uniqueness conclusion. The final proof applies `PhysicalPair.estimates` to the actual fields in both orders. It then obtains `PhysicalPair.boundary_inputs` and `analyticBridge`, which feed the geometric argument.

### Factorization on lines and in the full dual

[HadamardSplit.lean](paperlib/HadamardSplit.lean) splits the zeros of two normalized entire functions $f,g$ of order at most one with $f(t)f(-t)=g(t)g(-t)$. If $a,b$ are their orders at a zero, the two products use $\min(a,b)$ and $(a-b)_+$. The reflected excess accounts for the zeros of $g$. TauCeti's genus-one Hadamard theorem supplies the products and the logarithmic derivatives at zero.

[Rays.lean](paperlib/Rays.lean) applies this to the normalized transforms on $t v$, where $v$ is a real-linear functional with complex values. It proves the order bound, a uniform Jensen counting estimate and the derivative formula $v(c_K)$ with the actual centroid $c_K$. Under equal covariograms, [line_factorization](paperlib/LineFactors.lean) proves both identities of [Liu et al., (3.1)](https://arxiv.org/pdf/2612.06120#page=10) for every fixed $v$. The factors are entire in $t$, normalized to $1,V(K)$, with phases from $(c_K\pm c_L)/2$. The conclusion does not assert holomorphic dependence on $v$.

Multiplicities may coalesce on special lines. For instance, for the polynomials $f(x,y)=1+x+y^2$ and $g(x,y)=f(-x,-y)$, the restrictions have no common zeros when the direction has nonzero first coordinate. On the line $x=0$ they coincide. These polynomials illustrate the obstruction independently of convex bodies. [Gluing.lean](paperlib/Gluing.lean) therefore requires agreement with the two uncorrected canonical products only on a dense family of lines closed under conjugation. Appendix A explains how to exclude intersections of the residual divisors.

### Uniform bounds on real lines

For $K$ contained in the ball of radius $B$ around the origin, [RealRays.lean](paperlib/RealRays.lean) gives, for every real form $u$ and $t\in\mathbb C$,

$$
\max(|\operatorname{first}(u,t)|,|\operatorname{second}(u,t)|)
   \le \exp(2 B \lVert u\rVert |t|).
$$

This estimate includes exceptional directions and does not assume the existence of global factors. [HalfPlane.lean](paperlib/HalfPlane.lean) proves that a bound by one in the right half-plane survives replacing $1-cz$ by $1+\bar c z$ in a product with an entire function. [ReflectedProducts.lean](paperlib/ReflectedProducts.lean) applies this to finitely many pairs in the Hadamard product of $f(z)f(-z)$. It passes to the limit only in the original paired product. Positivity on the real axis permits cancellation. [Subproducts.lean](paperlib/Subproducts.lean) rescales each finite product to estimate the exponential corrections and proves the growth bound for every conjugation-invariant submultiset of zeros.

[CauchyJets.lean](paperlib/CauchyJets.lean) turns this into a bound $(2e B\lVert u\rVert)^k/k!$ for the degree-$k$ coefficients when $B>0$. The polynomial extensions agree with the products only on generic lines. Extending the estimate to real forms by continuity therefore needs density **among real directions**, as well as density in the complex dual. Both requirements are explicit in `Generic`.

### Local common zeros and regularity of the moments

The interface for the local construction is [`LocalCommonModels`](paperlib/LocalModels.lean). Fix a direction $x$ and a radius $R>0$. On a neighbourhood of $x$ choose a multiplicity function $m(v,a)$ on $|a|\le R$ with these properties.

1. It is bounded by the order of the normalized transform of $K$ on the line through $v$.
2. At every nearby centre, finitely many monic polynomials with holomorphic coefficients describe the chosen roots. Each cluster consists of roots tending to one nonzero centre. Labellings need continuity only at that centre. Equality against all real tests supported in the disk specifies the multiplicities, even on its boundary.
3. At each centre a nonzero holomorphic germ detects possible exceptions. Wherever the germ is nonvanishing nearby, the multiplicity must equal the smaller of the two orders on the whole disk. This maximality condition rules out simply choosing an empty family when there are persistent common zeros.

The choices for different centres and radii are independent. [LiuFactorization.lean](paperlib/LiuFactorization.lean) constructs these models for **any two bodies**, before the equality of covariograms is used. Appendix A.5 gives the polynomial argument.

* [DiscPolynomial.lean](paperlib/DiscPolynomial.lean) encloses the prescribed disk by a circle free of zeros, separately for each transform. Contour power sums and [Newton's identities](paperlib/FiniteTraces.lean) produce two monic polynomial families with holomorphic coefficients.
* [PolynomialFamily.lean](paperlib/PolynomialFamily.lean) selects the first principal subresultant coefficient that is nonzero as a germ. Away from its zeros the monic gcd has fixed degree. [GCDNumerator.lean](paperlib/GCDNumerator.lean) writes its coefficients as quotients and bounds them by the Mahler measure estimate for monic divisors.
* [QuotientCircle.lean](paperlib/QuotientCircle.lean) and [BoundedQuotient.lean](paperlib/BoundedQuotient.lean) extend each bounded quotient by Cauchy's formula on parallel disks. [HolomorphicGCD.lean](paperlib/HolomorphicGCD.lean) proves divisibility everywhere by continuity of monic division. At exceptional parameters this divisor can be smaller than the pointwise gcd.
* [ClusterLabels.lean](paperlib/ClusterLabels.lean) and [PolynomialChart.lean](paperlib/PolynomialChart.lean) separate the roots into clusters and verify the test identities, including collisions and roots on the cutoff circle.

[ClusterCount.lean](paperlib/ClusterCount.lean) isolates a root by a small circle. The number inside is locally constant, even at a collision. For two charts choose a nearby point where both agree with the lesser orders, then carry the count back to the original point. [LocalModels.lean](paperlib/LocalModels.lean) proves overlap compatibility and constructs one family on the full dual. [GenericFamily.lean](paperlib/GenericFamily.lean) uses Baire on the complex space and separately on the closed real slice, using [uniqueness on a real open set](paperlib/RealSlice.lean).

For $k\ge 2$ let $P_k(v)=\sum_a m(v,a)a^{-k}$. The following proof of the required case of [Ueda's power-sum lemma](https://doi.org/10.1215/kjm/1250521108) uses the linear Jensen bound.

* For $|b|=1$, put $w=a^{-k}$ and $d=T^{-2k}$. [ReflectedCut.lean](paperlib/ReflectedCut.lean) uses zero inside $|w|<d$ and $\Re(bw)(1-d^2/|w|^2)+3d\log(|w|/d)$ elsewhere. This is continuous, harmonic off the circle and nonnegative on the outer collar up to $2d$.
* [ZeroCluster.lean](paperlib/ZeroCluster.lean) uses TauCeti's symmetric root trace to sum local lower tests without requiring holomorphic labels. [LocalClusters.lean](paperlib/LocalClusters.lean) proves subharmonicity along entire parameter curves.
* If $N_v(r)\le Br$ on a compact set of parameters, [TraceEstimate.lean](paperlib/TraceEstimate.lean) bounds the error against $\Re(bP_k)$ by $B(5+3k(B+1))/T$ for $T\ge1$. [UniformMoments.lean](paperlib/UniformMoments.lean) obtains continuity and harmonicity on curves by applying [harmonic comparison](paperlib/HarmonicComparison.lean) to opposite phases.
* For each fixed nonzero $t$, a dense set has both $v$ and $tv$ generic. Continuity extends homogeneity to all parameters. For $f=P_k\circ\gamma$ the function $(1+z)^k f(z)$ is harmonic as well. [HarmonicProduct.lean](paperlib/HarmonicProduct.lean) recovers $f$ from the holomorphic Wirtinger derivatives near zero. [HarmonicLift.lean](paperlib/HarmonicLift.lean) gives joint holomorphy.

[CommonClusters.lean](paperlib/CommonClusters.lean) therefore proves [`RegularMoments`](paperlib/RegularMoments.lean) under these hypotheses. On the generic set $P_k$ agrees with the power sum formed from the lesser line orders. The argument does not assert regularity of the latter on exceptional lines.

[LogProduct.lean](paperlib/LogProduct.lean) interchanges the Taylor and zero sums on a small disk after proving absolute convergence. [CommonMoments.lean](paperlib/CommonMoments.lean) applies formal exponentiation to the sequence of homogeneous terms $-P_k/k$, with terms zero in degrees zero and one. For the other factor it first subtracts this series from the logarithm of the centred transform of $K$. [CommonGerm.lean](paperlib/CommonGerm.lean) proves joint analyticity of that transform and provides an alternative route given just one analytic germ realizing the common product.

[Coefficients.lean](paperlib/Coefficients.lean) assembles the two series. The disk argument in [DiskType.lean](paperlib/DiskType.lean) gives the bound with $2R$ for complex directions from a coefficient bound with $R$ on real directions. The series converge uniformly on each bounded ball. Their sums are holomorphic by TauCeti's uniform limit and finite-dimensional analyticity theorems. Taylor expansion gives agreement on generic lines. Continuity and the centroid phases give `LocalCommonModels.factorization` on the full dual. [LiuFactorization.lean](paperlib/LiuFactorization.lean) discharges the local assumptions. [LiuFourier.lean](paperlib/LiuFourier.lean) specializes to the kernel $e^{-i\sum_j z_j x_j}$ and proves `Matheron.Liu.fourier_factorization`, including $\alpha(0)=1$, Hermitian symmetry and finite exponential type for both factors.

[DualFourier.lean](paperlib/DualFourier.lean) converts to the functional $u\mapsto\langle x,u\rangle-2\pi i\langle\xi,u\rangle$. Given the global factors, [ShiftProducts.lean](paperlib/ShiftProducts.lean) proves holomorphy, Hermitian symmetry, a common exponential rate and square integrability on real frequencies for the shifted products in both orders. Their moduli there equal those of Fourier transforms of exponentially weighted indicators. `Factorization.compact` applies the following uniform inversion theorem.

[PWContour.lean](paperlib/PWContour.lean) and [PWGaussian.lean](paperlib/PWGaussian.lean) move the regularized inverse integral by $\xi\mapsto\xi+zx$. It is entire in $z$ and constant for real $z$. [PWBound.lean](paperlib/PWBound.lean) and [PWSupport.lean](paperlib/PWSupport.lean) use $z=it$ to prove decay as $t\to\infty$ outside a fixed ball. [PWInversion.lean](paperlib/PWInversion.lean) passes to a real inverse in $L^2$ and recovers equality at every real frequency. In [PaleyWiener.lean](paperlib/PaleyWiener.lean) the compact set is chosen before the multiplicative constant in the growth bound. Appendix B spells out the estimates.

### Real frequencies and localization

[Assembly.lean](paperlib/Assembly.lean) starts with two Hermitian factors, normalized by $\alpha(0)=1$. They are holomorphic along the lines in [Continuation.lean](paperlib/Continuation.lean), and their real parts on the imaginary axis are $C^1$. The unshifted products are Fourier transforms of the two indicators. At each nonzero shift the two products on **real frequencies** must admit real $L^2$ inverses in a single auxiliary convex body $C\supset K\cup L$, independent of the shift. [LiuInverses.lean](paperlib/LiuInverses.lean) combines the construction with localization and the weighted identity. The zero extensions are represented by `tilted`.

The line parameter $z$ corresponds to $2\pi\xi+zx+iw$. The identity theorem extends the formula from real $z$ to $z=i$. The integral of the compact inverse is holomorphic by local domination of the derivative. [Localization.lean](paperlib/Localization.lean) applies Plancherel first on $C$. For every fixed shift $w$ the mass of $p_w^2$ in $C\cap\{v\cdot u>h_K(v)+\delta\}$ is at most
$$
e^{2h_C(w)-2t\delta} V(K),\qquad t\ge 0,\quad\delta>0 .
$$
A countable subcover of the complement gives vanishing almost everywhere off $K$ for this shift. The argument for $L$ is identical. The factor product on the imaginary axis is positive, so normalization, reality and continuity give positive individual factors. `CompactFactors.assemble` constructs the two logarithms and the localized Fourier pair.

### Fields on the bodies

[ShiftDistance.lean](paperlib/ShiftDistance.lean) identifies $\int_K(p_w-1)^2$ with $\int_L(e^{w\cdot y}-1)^2$. [ShiftBounds.lean](paperlib/ShiftBounds.lean) bounds the difference quotients in $L^2(K)$ for sufficiently small positive steps. [WeakField.lean](paperlib/WeakField.lean) and [ShiftField.lean](paperlib/ShiftField.lean) extract a weak limit for each coordinate. Testing the limit against $e^{x\cdot y}$ and differentiating the scalar identity yields
$$
\int_K e^{x\cdot y} X_i(y)\,dy=Z_K(x)\,\partial_i(A-B)(x).
$$
[PhysicalField.lean](paperlib/PhysicalField.lean) assembles the coordinates and proves the radial mean formula. [PhysicalPair.lean](paperlib/PhysicalPair.lean) gives both fields for the same Fourier factors, with $B$ reflected for the field on $L$. It allows a different subsequence for each component. Only weak convergence is required.

### Exit and energy estimates

[ExitEnergy.lean](paperlib/ExitEnergy.lean) applies Plancherel to translated differences. [ExitTest.lean](paperlib/ExitTest.lean) identifies the linear term in their squared norm with the two exit integrals. [ExitExpansion.lean](paperlib/ExitExpansion.lean) bounds the remainder by four times the squared increment norm. [ExitLimit.lean](paperlib/ExitLimit.lean) and [ExitIdentity.lean](paperlib/ExitIdentity.lean) pass to the limit. [PhysicalPair.exits](paperlib/PhysicalExit.lean) gives (2.5) componentwise in both orders, for every displacement.

[WeightFirst.lean](paperlib/WeightFirst.lean) and [WeightSecond.lean](paperlib/WeightSecond.lean) pair opposite shifts. [WeightBound.lean](paperlib/WeightBound.lean) bounds their weighted difference quotients uniformly in the tilt. [PhysicalPair.energy](paperlib/PhysicalEnergy.lean) tests each weak limit against its own exponentially weighted component. This gives a finite constant independent of the tilt. The numerical constant in the paper is sharper.

[CapContraction.lean](paperlib/CapContraction.lean) contracts about a support point. [CapMass.lean](paperlib/CapMass.lean) absorbs the integral outside a fixed depth and [CapEstimate.lean](paperlib/CapEstimate.lean) bounds energy on every cap. [CapGeometry.lean](paperlib/CapGeometry.lean), [CapCenter.lean](paperlib/CapCenter.lean) and [CapSelection.lean](paperlib/CapSelection.lean) select disjoint half-sized copies. The proof uses covering factor $4\cdot2^n$ for a finite selection. [CapShell.lean](paperlib/CapShell.lean) starts with a finite cover at twice the desired depth. It bounds strip volume by contraction about an inball centre. [CapPacking.lean](paperlib/CapPacking.lean) sums the cap inequalities. [PhysicalPair.control](paperlib/PhysicalCaps.lean) bounds the integral of $1+|X|^2$ by a constant times the cap volume or the shell thickness, respectively. A shell consists of the points of the body with deficit at most the given thickness for at least one unit normal.

### Inversion of boundary windows

[Strips.lean](paperlib/Strips.lean) proves that an even positive measure on the unit normals $u$ and depths $s>0$, with mass $O(T)$ on $0<s<T$, is determined by the masses of $0<s<|\langle u,v\rangle|$ for all $v$. The map $x=u/s$ turns these windows into absolute projection tails. Its inverse is $(x/\|x\|,1/\|x\|)$, so an atom at the origin never occurs.

[Tails.lean](paperlib/Tails.lean) proves the inversion for even measures on punctured space. The tail bound gives integrability of $1-\cos\langle x,v\rangle$ by the layer-cake formula. For $D(v)$ equal to the integral of this defect, the second difference
$$
D(v+b)+D(v-b)-2D(v)=2\int \cos\langle x,v\rangle\,(1-\cos\langle x,b\rangle)\,d\mu(x)
$$
determines each finite weighted measure by Fourier uniqueness. Cancelling the weights on a countable open cover recovers the original measure off zero.

[Kernel.lean](paperlib/Kernel.lean) integrates $r e^{-rs}$ over positive depths and justifies Fubini, including near $r=0$. [Layers.lean](paperlib/Layers.lean) encodes each signed vector coordinate as a difference of two positive measures. Equality on windows is expressed using sums of positive measures. Only after inversion are the integrals of the test $\psi(u)u_i$ with the depth weight subtracted. These tests are even for odd $\psi$.

[RadialSurface.lean](paperlib/RadialSurface.lean) gives a joint parametrization of boundary points and outer normals. In dimension at least two the pushforwards are boundary Hausdorff measure and PaperLib's area measure, respectively. [StripCylinder.lean](paperlib/StripCylinder.lean), [StripIntegrals.lean](paperlib/StripIntegrals.lean), [BoundaryShell.lean](paperlib/BoundaryShell.lean) and [GeometricTrace.lean](paperlib/GeometricTrace.lean) construct the geometric comparison trace, prove kernel integrability and calculate both its exit and smooth moments.

[WeakStrips.lean](paperlib/WeakStrips.lean), [StripDensity.lean](paperlib/StripDensity.lean) and [LayerExtraction.lean](paperlib/LayerExtraction.lean) extract a single subsequence for all directions and tests from bounded densities. [BoundaryEstimates.lean](paperlib/BoundaryEstimates.lean) then proves `LayerLimits`. The exit limits in that deduction now come from the physical fields.

[TangentExit.lean](paperlib/TangentExit.lean) uses separation and compactness of the sphere to prove that inward displacements enter a body at a regular point. [TangentWindow.lean](paperlib/TangentWindow.lean) computes the limiting exit indicator along each ray with unit normal component. [WindowFrame.lean](paperlib/WindowFrame.lean) uses uniqueness of the normal almost everywhere and excludes the single grazing depth for each point and fixed displacement. [WindowNorm.lean](paperlib/WindowNorm.lean) proves mean-square convergence on finite strips. [WindowPairing.lean](paperlib/WindowPairing.lean) bounds the pairing error against moving fields with uniformly bounded strip energy.

[DepthRay.lean](paperlib/DepthRay.lean), [DepthChart.lean](paperlib/DepthChart.lean) and [DepthVolume.lean](paperlib/DepthVolume.lean) give the radial change of variables. At the point $p$ with unit normal $u$, set $H=\langle p-c,u\rangle$ for an interior point $c$. The ray is $b=(p-c)/H$. Pulling $x=p-tsb$ back to the sphere and depth gives
$$
dx/t=\mathbf 1_{0<s<H/t}(1-ts/H)^{n-1}\,dS(p)\,ds .
$$
[DepthSlab.lean](paperlib/DepthSlab.lean) proves the signed formula. [DepthEnergy.lean](paperlib/DepthEnergy.lean) transfers the physical shell bound to the moving fields. [DepthSupport.lean](paperlib/DepthSupport.lean) puts both exits in one fixed strip, which may have to extend beyond $\|v\|$ on oblique rays.

[DepthWindow.lean](paperlib/DepthWindow.lean) controls the error between the normalized volume exits and the radial window at scale $t$. [DepthTrace.lean](paperlib/DepthTrace.lean) evaluates the limit for continuous comparison fields. [`PhysicalPair.windows`](paperlib/DepthFlux.lean) uses these results and the exact exit identity to prove the two window limits before any subsequence extraction. Each field is measured on its own body and its limiting flux is computed on the opposite body.

[DepthLaw.lean](paperlib/DepthLaw.lean) chooses a single positive function
$$
w(s) = \int_0^1 r e^{-rs}\,dr .
$$
It is decreasing, integrates to one and dominates every cutoff kernel. On boundary parameters and depths use $d\mu=dS\,ds/w(s)$. By [the layer-cake bound](paperlib/StripIntegrals.lean), linear growth of the square integral of the field $W$ on strips controls $\int w(s)|W|^2\,dS\,ds$. Thus the densities $w(s)(W_i)^\pm/2$ are uniformly bounded in $L^2(\mu)$. The factor $1/2$ compensates for adding the reflected measure. The window indicators and the smooth tests belong to the same space.

[DepthSamples.lean](paperlib/DepthSamples.lean) constructs those densities and proves both moment identities at every positive scale. The normal map is applied after weak extraction, so a whole face may map to a single direction. [`PhysicalPair.smoothSamples`](paperlib/BoundaryEstimates.lean) identifies the full limits of the ray integrals for every admissible cutoff and continuous odd test in both orders. It uses no normal comparison hypothesis.

[NormalKernel.lean](paperlib/NormalKernel.lean) bounds the comparison term uniformly using the range of the Fourier gradient. Integrating out depth gives the desired smooth Fourier average. [NormalWeight.lean](paperlib/NormalWeight.lean) shows that the integral changes by $o(1)$ on inserting the radial volume factor. This puts the field and the comparison term in the same coordinates with the same weight.

[ConePatch.lean](paperlib/ConePatch.lean) produces a compact graph of regular contact pairs outside a set of arbitrarily small area. [ConeRegular.lean](paperlib/ConeRegular.lean) proves uniform separation of the other directions, uniform entry, and the inclusion of each fixed transverse disk after scaling by the cap depth. [ConeCells.lean](paperlib/ConeCells.lean) proves invariance of the minimizing plane along rays, the exact cell inequalities on each slice, and the transverse frequency correction. These geometric lemmas are available separately.

### Comparing the field with the true normal

For each compact regular patch, [CapPolar.lean](paperlib/CapPolar.lean) controls every linear form normalized on the cap. The slopes are $o(1/\omega)$ uniformly as the depth $\omega$ tends to zero. [NormalShift.lean](paperlib/NormalShift.lean) uses integration by parts on translated frequency rays to test the field with exponentials. [LaplaceApproximation.lean](paperlib/LaplaceApproximation.lean) proves weighted approximation by exponential sums. [NormalProducts.lean](paperlib/NormalProducts.lean) extends the comparison to a fixed number of bounded continuous factors.

[ConeFan.lean](paperlib/ConeFan.lean) approximates each cell by a product of continuous ramps. A net in the polar norm bounds the number of factors independently of the number of faces. A volume estimate at the centroid bounds the error even for thin cells. [ConeComparison.lean](paperlib/ConeComparison.lean) sums the errors and supplies a measurable choice of supporting planes.

[PlaneDepth.lean](paperlib/PlaneDepth.lean) exhausts the regular graph up to a summable area error. [PlaneTests.lean](paperlib/PlaneTests.lean) controls the varying field with its weighted second moment. [PlaneNormal.lean](paperlib/PlaneNormal.lean) controls the varying Fourier kernel even though the frequency tends to infinity. [NormalComparison.lean](paperlib/NormalComparison.lean) passes to a diagonal subsequence of each sequence, proving the full limit in `BoundaryEstimates`. Applying this argument in both orders proves `PhysicalPair.estimates`.

## Reproduction

Use the pinned FormalPapers checkout below. The commands select the external modules from the source imports. Run them in a POSIX shell from the repository root.

```sh
git clone --branch v4.36.0 --depth 1 https://github.com/google-deepmind/formal-papers.git ../formal-papers
modules=$(awk '$1 == "import" && $2 ~ /^(Mathlib|PaperLib|TauCeti)[.]/ {print "+" $2}' \
  matheron/*.lean matheron/paperlib/*.lean | sort -u)
(cd ../formal-papers && lake exe cache get && lake build $modules)
./matheron/paperlib/verify.sh ../formal-papers
```

The [verification script](paperlib/verify.sh) checks the revision and toolchain and compiles the shared files into a separate directory. Alternatively, with Lean 4.36.0 on `PATH` and the built dependencies on `LEAN_PATH`, run `./matheron/paperlib/verify.sh` without arguments. The targeted dependency build must include the TauCeti modules for Arzelà–Ascoli, Vitali's theorem and Brunn–Minkowski equality, the Mathlib modules for Krein–Milman, extreme points and measure support, and the PaperLib modules. [SurfaceAudit.lean](paperlib/SurfaceAudit.lean) checks explicit statements of the main results, then applies the same three-axiom allowlist to all non-internal declarations in the imported `Matheron` namespace, including definitions and generated declarations. The audit reports the names returned by `Lean.collectAxioms` and fails if any entry uses an additional axiom.
