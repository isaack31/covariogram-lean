import DepthChart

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

open Convex TauCeti
variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

private theorem cut_ray (u : S) (f : V → ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^(n-1)) *
        K.indicator f (B.centre + r • u.val)) =
    ∫⁻ r in Ioo 0 (B.radius u), ENNReal.ofReal (r^(n-1)) * f (B.centre + r • u.val) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (B.radius u)] with r ne
  by_cases hr : 0 < r
  · have h0 := interior_subset B.zero
    have mem : B.centre + r • u.val ∈ K ↔ r < B.radius u := by
      rw [← B.centred_iff, smul_mem_iff_le_radialFun B.centred.isCompact
        (B.centred.convex.starConvex h0) h0 (ne_zero_of_mem_unit_sphere u) hr.le]
      exact ⟨fun h => lt_of_le_of_ne h ne,le_of_lt⟩
    by_cases h : r < B.radius u <;> simp [Set.indicator,mem,hr,h]
  · simp [Set.indicator,hr]

/-- Pull back Lebesgue measure to the very same sphere law as the one
used for the limiting normal tests, at every strictly positive scale. -/
theorem depth_volume (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    {f : V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in K, f x) = ENNReal.ofReal t *
      ∫⁻ z, ENNReal.ofReal (B.weight t z) * f (B.depthPoint t z) ∂B.depths := by
  let : Nontrivial V := Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  have m : Measurable (fun x => K.indicator f (B.centre + x)) :=
    (hf.indicator hK.compact.measurableSet).comp (measurable_const.add measurable_id)
  have g : Measurable (fun z => ENNReal.ofReal (B.weight t z) * f (B.depthPoint t z)) :=
    (B.weight_meas t).ennreal_ofReal.mul (hf.comp (B.depthPoint_meas t))
  have d : Measurable (fun u => ENNReal.ofReal (B.radius u ^ (n-1) / B.cosine u)) :=
    ((B.radius_meas.pow_const _).div B.cosine_meas).ennreal_ofReal
  unfold radius cosine centred at d
  rw [← lintegral_indicator hK.compact.measurableSet, ← lintegral_add_left_eq_self _ B.centre,
    lintegral_eq_lintegral_toSphere_lintegral_Ioi m, finrank_euclideanSpace_fin,
    depths, lintegral_prod _ g.aemeasurable, B.polar, polarLaw,
    lintegral_withDensity_eq_lintegral_mul _ d (g.lintegral_prod_right'
      (ν := volume.restrict (Ioi (0 : ℝ)))),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro u
  simp only [Pi.mul_apply,B.cut_ray,depthPoint_eq]
  exact depth_ray (n-1) (B.radius_pos u) (B.cosine_pos u) ht
    (fun r => f (B.centre + r • u.val))

end BoundaryFrame

end Matheron.Surface
