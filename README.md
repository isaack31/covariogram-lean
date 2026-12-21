# A Complete Classification of Covariogram Ambiguities for Convex Bodies in ℝ⁶

**Emile BUNEL HORRIERE** · 21 December 2026 · [Zenodo](https://doi.org/10.5281/zenodo.25500912) · [Lean 4 proof](matheron/paperlib/SixAudit.lean#L11)

**[Read the 10-page article](output/pdf/covariogram-dimension-six.pdf)** · Theorem 1 on page 1 · [LaTeX source](matheron/covariogram-dimension-six.tex)

The covariogram of a body records the volume it shares with each translate. Translation and reflection in a point preserve this function. **For all convex bodies in dimension six, the only other possibility is a product with one factor reflected.** This classification requires no smoothness, polytope assumption or diameter bound.

## Theorem 1

Let $K$ and $L$ be compact convex subsets of $\mathbb R^6$ with nonempty interior. They have equal covariograms and are inequivalent under translation and point reflection if and only if a common linear change of coordinates and independent translations put them in one of the forms

$$
(A\times B,\ A\times(-B)) \quad\text{or}\quad (A\times B,\ (-A)\times B).
$$

Neither factor has a centre of symmetry. Their dimensions are $2+4$ or $3+3$. The corresponding factor dimensions are $2+2$ in dimension four and $2+3$ in dimension five.

## The article and the archive

The ten-page article presents [Corollary 59](output/pdf/covariogram-classification.pdf#page=105) as Theorem 1. It gives the reduction and the common-line argument, cites three technical results from the 109-page edition for the common plane, and explains the alternative Lean argument on pages 9–10.

The [version 2.0.0 archive](https://github.com/isaack31/covariogram-lean/releases/tag/v2.0.0) contains the three manuscripts below and the formal proof. The ten-page article is available separately on GitHub.

| Archived manuscripts | Contents |
| --- | --- |
| [Short edition](output/pdf/covariogram-classification.pdf) · 109 pages | [Corollary 59](output/pdf/covariogram-classification.pdf#page=105), [outline of the formal proof](output/pdf/covariogram-classification.pdf#page=106) and [the contact estimate](output/pdf/covariogram-classification.pdf#page=107) |
| [Extended edition](output/pdf/covariogram-dimension.pdf) · 213 pages | [The same corollary](output/pdf/covariogram-dimension.pdf#page=134) with additional criteria, stability results and appendices |
| [A sharp diameter bound for covariogram ambiguity](output/pdf/covariogram-width.pdf) · 18 pages | Uniqueness if the diameter is at most $2\sqrt{2}$ times the inradius. In every dimension at least four the bound is sharp and no ambiguous body attains it. This companion paper is unchanged. |

The two editions share [one manuscript](matheron/covariogram-dimension.tex). The [short edition](matheron/covariogram-classification.tex) selects the sections needed for classification and keeps the original result numbers. The [diameter paper](matheron/covariogram-width.tex) includes the [factorization section](matheron/factor-section.tex).

## Formal verification

**Version 2 completes the Lean proof in dimension six.** The [first release](https://doi.org/10.5281/zenodo.25215074) stated Corollary 59 on paper and left two hypotheses in the formal converse. The [proof audit](matheron/CLASSIFICATION-AUDIT.md) explains how the analytic and geometric arguments now discharge both.

Start with the [expanded theorem](matheron/paperlib/SixAudit.lean#L11), which spells out the volumes, the two trivial equivalences and the product coordinates. The [main theorem](matheron/paperlib/ClassificationSix.lean#L12) proves both directions. The formal proof uses an alternative route through planar polygons. Its scope is the classification itself. Some intermediate arguments in the manuscripts remain outside the formalization.

| Dimension or criterion | Lean source |
| --- | --- |
| Uniqueness in dimension three, following [Liu, Lu, Sun and Yang](https://arxiv.org/abs/2612.06120v1) | [LowDimension](matheron/paperlib/LowDimension.lean) |
| Classification in dimensions four and five | [ClassificationFour](matheron/paperlib/ClassificationFour.lean) and [ClassificationFive](matheron/paperlib/ClassificationFive.lean) |
| Classification in dimension six | [ClassificationSix](matheron/paperlib/ClassificationSix.lean) and [SixAudit](matheron/paperlib/SixAudit.lean) |
| Diameter criterion and sharpness | [Criterion](matheron/paperlib/Criterion.lean) and [SharpCriterion](matheron/paperlib/SharpCriterion.lean) |

The [verification guide](matheron/LEAN.md) gives the pinned dependencies and commands for Lean 4.36.0. The focused run covers 978 modules. The full run covers 1,089 modules and checks the transitive axioms of 7,477 distinct declarations. [Selected axiom reports](verification/axioms.txt) cover the main theorem, its expanded statement and three key steps.

## Authorship and citation

Emile BUNEL HORRIERE directed this work. OpenAI Codex agents assisted with the arguments, literature searches, formalization, writing and cross-checks. The preprints await independent human review. No priority claim is made.

Use [CITATION.cff](CITATION.cff) for bibliographic information. The preprints are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External dependencies retain their own licences.
