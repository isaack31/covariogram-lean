# Covariograms of convex bodies

**Emile BUNEL HORRIERE** · Research preprints and Lean 4 proofs · 14 December 2026

The covariogram of a body records the volume it shares with each translate. A translation or reflection in a point leaves that function unchanged. Which other pairs of convex bodies can have the same covariogram?

## Preprints

### [Covariogram ambiguity for convex bodies in dimensions at most six](output/pdf/covariogram-dimension.pdf)

In dimensions four and five, every inequivalent pair with equal covariograms consists, after a common linear change of coordinates and independent translations, of products differing by reflection of one factor. Neither factor is centrally symmetric. The factors have dimensions 2 and 2, or 2 and 3. Lean verifies both directions of these classifications.

**Dimension six is a proposed proof.** [Corollary 59, page 134](output/pdf/covariogram-dimension.pdf#page=134) proposes that the same description holds with factors of dimensions 2 and 4 or 3 and 3. Lean proves that these products give inequivalent pairs and reduces the converse to two explicit hypotheses. It verifies several steps of the converse. The full implication still needs verification.

[Manuscript source](matheron/covariogram-dimension.tex) · [Formal statements and remaining hypotheses](matheron/LEAN.md#the-conditional-classification-in-dimension-six)

### [A sharp diameter bound for covariogram ambiguity](output/pdf/covariogram-width.pdf)

In every dimension at least two, a convex body of diameter at most $2\sqrt{2}$ times its inradius is determined up to translation and point reflection. In each dimension at least four, the ambiguous ratios have infimum $2\sqrt{2}$ and never attain it. Lean verifies the bound, sharpness and non-attainment.

[Manuscript source](matheron/covariogram-width.tex) · [Included section](matheron/factor-section.tex) · [Sharp bound](matheron/paperlib/SharpCriterion.lean)

## Formal verification

Follow the [reproduction instructions](matheron/LEAN.md#reproduction) from the repository root. The [verification script](matheron/paperlib/verify.sh) uses Lean 4.36.0 and the pinned FormalPapers revision. It compiles 391 project modules with warnings treated as errors and runs a separate [statement and axiom audit](matheron/paperlib/SurfaceAudit.lean).

The [audit output](verification/axioms.txt) covers 2,927 distinct declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [proof guide](matheron/LEAN.md) includes the verification work completed after Section 9 of the longer preprint was written.

| Question | Lean statement |
| --- | --- |
| Uniqueness in three dimensions, following [Liu, Lu, Sun and Yang](https://arxiv.org/abs/2612.06120v1) | [`uniqueness_three`](matheron/paperlib/LowDimension.lean) |
| Product classification in four and five dimensions | [`classification_four`](matheron/paperlib/ClassificationFour.lean) and [`classification_five`](matheron/paperlib/ClassificationFive.lean) |
| Conditional classification in six dimensions | [`classification_six_of_horizontal`](matheron/paperlib/SlopePolynomial.lean) |
| Supporting sections and two scales | [`split_of_scale_contacts`](matheron/paperlib/ContactScales.lean) |
| Choice of one comparison point over a time interval | [`long_anchor`](matheron/paperlib/AngularAnchor.lean) |
| Common frequency for a specified chord profile | [`common_chord_frequency`](matheron/paperlib/ChordDensity.lean) |

## Authorship and review

Emile BUNEL HORRIERE directed this work. OpenAI Codex agents assisted with the arguments, literature searches, formalization, writing and cross-checks. The preprints await independent human review. No priority claim is made.

Use [CITATION.cff](CITATION.cff) for bibliographic information. The preprints are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External dependencies retain their own licences.
