import StripCylinder

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}


private theorem affine_ray (f : ℝ → ℝ≥0∞) (r : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ x, f x) = ENNReal.ofReal a * ∫⁻ s, f (r - a * s) := by
  have em : MeasurableEmbedding (fun s : ℝ => a * s) := measurableEmbedding_const_smul₀ ha.ne'
  have sc := Measure.map_addHaar_smul (volume : Measure ℝ) ha.ne'
  simp only [smul_eq_mul,Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr ha)] at sc
  rw [← em.lintegral_map (μ := volume) (fun y => f (r - y)),
    sc,
    lintegral_smul_measure, smul_eq_mul, lintegral_sub_left_eq_self, ENNReal.ofReal_inv_of_pos ha,
    ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- At scaled normal depth s, the radial coordinate is r − ts/k.
The cutoff is necessary even in dimension one. -/
def jacobi (d : ℕ) (h t s : ℝ) : ℝ :=
  if t*s < h then (1 - t*s/h)^d else 0

theorem depth_ray (d : ℕ) {r k t : ℝ} (hr : 0 < r) (hk : 0 < k) (ht : 0 < t)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo 0 r, ENNReal.ofReal (x^d) * f x) =
      ENNReal.ofReal t * (ENNReal.ofReal (r^d/k) *
        ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (jacobi d (r*k) t s) * f (r - t/k*s)) := by
  rw [← lintegral_indicator measurableSet_Ioo, affine_ray _ r (div_pos ht hk),
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro s
  have hi : r - t/k*s < r ↔ 0 < s := by
    rw [sub_lt_self_iff, mul_pos_iff_of_pos_left (div_pos ht hk)]
  have lo : 0 < r - t/k*s ↔ t*s < r*k := by
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hk]
  simp only [Set.indicator,mem_Ioo,mem_Ioi,hi,lo,jacobi]
  split_ifs with h hs hd
  · rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal (r^d/k)),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have eq : r - t/k*s = r * (1 - t*s/(r*k)) := by field_simp
    rw [eq,mul_pow]
    congr 2
    ring
  all_goals first | tauto | simp_all

end Matheron.Surface
