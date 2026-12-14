import Widths
import Mathlib.Topology.MetricSpace.HausdorffDistance

open MeasureTheory Set Metric Module Filter
open scoped Pointwise Topology
noncomputable section
namespace Matheron

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-- A homothetic copy of K fits inside each contracted overlap.
Compare Bianchi--Gardner--Kiderlen, Lemma 6.3. -/
theorem Body.contracted_overlap (hK : Body K) {x : E} (hx : x ∈ K - K)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ENNReal.ofReal (s ^ finrank ℝ E) * volume K ≤ covariogram K ((1-s) • x) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  have mass := volume.addHaar_image_homothety a s K
  rw [abs_of_nonneg (pow_nonneg hs _)] at mass
  rw [← mass]
  apply measure_mono
  rintro _ ⟨z,hz,rfl⟩
  have mix (w) (hw : w ∈ K) : (1-s) • w + s • z ∈ K :=
    hK.convex hw hz (sub_nonneg.mpr hs') hs (sub_add_cancel _ _)
  change s • (z-a) + a ∈ K ∧ s • (z-a) + a - (1-s) • (a-b) ∈ K
  constructor
  · convert mix a ha using 1
    module
  · convert mix b hb using 1
    module

private theorem close_difference (hK : Body K) {ε : ENNReal}
    (small : ∀ x, covariogram L x = 0 → covariogram K x ≤ ε)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (gap : ε < ENNReal.ofReal (s ^ finrank ℝ E) * volume K) {D : ℝ} (d : diam K ≤ D) :
    ∀ x ∈ K - K, ∃ y ∈ L - L, dist x y ≤ s * D := by
  intro x hx
  have pos : covariogram L ((1-s) • x) ≠ 0 :=
    fun h => (gap.trans_le (hK.contracted_overlap hx hs hs')).not_ge (small _ h)
  obtain ⟨z,hz,hz'⟩ := nonempty_of_measure_ne_zero
    (show volume (overlap L ((1-s) • x)) ≠ 0 from pos)
  refine ⟨(1-s) • x, ⟨z,hz,_,hz',sub_sub_cancel _ _⟩, ?_⟩
  rw [dist_eq_norm, show x - (1-s) • x = s • x by module, norm_smul,Real.norm_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  exact (dist_eq_norm a b) ▸ (dist_le_diam_of_mem hK.compact.isBounded ha hb).trans d

/-- Only the errors where one overlap vanishes are needed. The bound controls
the difference bodies and requires no uniqueness assumption. -/
theorem difference_stability (hK : Body K) (hL : Body L) {ε : ENNReal} {D s : ℝ}
    (smallK : ∀ x, covariogram L x = 0 → covariogram K x ≤ ε)
    (smallL : ∀ x, covariogram K x = 0 → covariogram L x ≤ ε)
    (dk : diam K ≤ D) (dl : diam L ≤ D) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ek : ε < ENNReal.ofReal (s ^ finrank ℝ E) * volume K)
    (el : ε < ENNReal.ofReal (s ^ finrank ℝ E) * volume L) :
    hausdorffDist (K - K) (L - L) ≤ s * D :=
  hausdorffDist_le_of_mem_dist (mul_nonneg hs (diam_nonneg.trans dk))
    (close_difference hK smallK hs hs' ek dk) (close_difference hL smallL hs hs' el dl)

end Matheron
