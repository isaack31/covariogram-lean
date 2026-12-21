# Reproducing the Lean 4 verification

## The classification in dimension six

[ClassificationSix.lean](paperlib/ClassificationSix.lean#L12) proves the following equivalence under precisely two hypotheses, `Body K` and `Body L`, for subsets of Euclidean six-space.

```lean
(covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L
```

[SixAudit.lean](paperlib/SixAudit.lean#L11) expands both hypotheses and the equivalence in the language of Mathlib. The volume equality holds for every displacement. There is one common linear isomorphism for the pair, two translations and one reflected factor. Each factor is a compact convex body with nonempty interior in its own space and has no centre of symmetry. This is [Corollary 59](../output/pdf/covariogram-classification.pdf#page=105).

The [proof audit](CLASSIFICATION-AUDIT.md) follows the analytic tests on the two planar quotients and the [geometric argument](paperlib/RayFrontier.lean#L34). The latter uses a [finite-ray theorem](paperlib/PolygonRaysComplete.lean#L52) about planar polygons. The distinction between the manuscript and Lean matters when checking intermediate claims. Both routes give the same final equivalence.

## Reproduction

Install Git and [elan](https://github.com/leanprover/elan). Run the shell commands from the root of this archive. The pinned checkout supplies Lean 4.36.0, Mathlib, PaperLib and TauCeti. The cache command downloads archives. The Lake options restore just the required compiled imports and their dependencies. Allow sufficient space for the download even with selective extraction.

```sh
git clone --branch v4.36.0 --depth 1 https://github.com/google-deepmind/formal-papers.git ../formal-papers
modules=$(awk '$1 == "import" && $2 ~ /^(Mathlib|PaperLib|TauCeti)[.]/ {print "+" $2 ":olean"}' \
  matheron/*.lean matheron/paperlib/*.lean | sort -u)
(cd ../formal-papers &&
  test "$(git rev-parse HEAD)" = 73c76b4ba5589d4214cc55baeacc7d3984d29c86 &&
  lake exe cache get --no-unpack &&
  LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build $modules)
```

The [shell script](paperlib/verify.sh) checks the revision and toolchain, compiles each selected module from source in dependency order and treats warnings as errors. The two modes use separate output directories.

| Scope | Command | Final module |
| --- | --- | --- |
| Both forms of Corollary 59 | `sh matheron/paperlib/verify.sh --six ../formal-papers` | `SixAudit` (978 modules including dependencies) |
| The whole release | `sh matheron/paperlib/verify.sh ../formal-papers` | `SurfaceAudit` (1,089 modules including dependencies) |

To inspect the build order without Lean, replace `../formal-papers` with `--plan` in either invocation. The complete plan also rejects an omitted module in `paperlib`.

### Axiom and kernel checks

[VerifyAxioms](VerifyAxioms.lean) rejects any transitive dependency on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The [full audit](paperlib/SurfaceAudit.lean) checks explicit mathematical statements and all public, non-internal declarations in the imported `Matheron` namespace. The two declarations printed by `SixAudit` also occur in the full audit. Count distinct names when comparing the output to the reported 7,477 declarations.

[Selected output](../verification/axioms.txt) records five lines from the axiom inspection. To regenerate them and replay the proof from an empty kernel environment, first perform the focused run above, then use the following commands.

```sh
(
  set -e
  export LEAN_PATH="$PWD/.lake/build/matheron-4.36-six${LEAN_PATH:+:$LEAN_PATH}"
  cd ../formal-papers || exit 1
  lake env lean --stdin <<'LEAN'
import SixAudit
#print axioms Matheron.direction_tests_of_overlap
#print axioms Matheron.classification_six_of_polygon_rays
#print axioms Matheron.DoubleTilt.polygon_ray_test
#print axioms Matheron.classification_six
#print axioms Matheron.classification_six_expanded
LEAN
  lake env leanchecker --fresh SixAudit
)
```

[Evidence and scope](CLASSIFICATION-AUDIT.md#evidence-and-scope) details the verification runs and their limitations. The [version 1 guide](https://github.com/isaack31/covariogram-lean/blob/v1.0.0/matheron/LEAN.md) documents the earlier, conditional proof.

## Source and archive checks

From the repository root, `shasum -a 256 -c SHA256SUMS` checks the release files. The separate checksum list attached to the release covers the three PDFs and the source ZIP.

To rebuild the classification manuscripts, run pdfLaTeX three times on each of `covariogram-classification.tex` and `covariogram-dimension.tex` from the `matheron` directory. The short edition inputs the extended source. The optional [rational calculation](four_rays.py) belongs to the extended appendix. The Lean proof is independent of its execution.
