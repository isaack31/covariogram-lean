import ShiftBounds
import ExitTest

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Exit
open scoped FourierTransform

theorem tilt_limit (hK : Body K) (a v : E) :
    Tendsto (fun t => ∫ y in K, test K a y * increment Tilt v t y) (𝓝[>] 0)
      (𝓝 (∫ y in K, test K a y * ⟪v,y⟫)) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  obtain ⟨D,bd⟩ := tilt_bound hK v
  have mi := test_mem hK a
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖test K a y‖ * D)
    (Eventually.of_forall fun t => ?_) ?_
    ((mi.integrable (by norm_num)).norm.mul_const _) (Eventually.of_forall fun y => ?_)
  · have c : Continuous (increment Tilt v t) := by unfold increment Tilt; fun_prop
    exact mi.aestronglyMeasurable.mul c.aestronglyMeasurable
  · filter_upwards [bd] with t ht
    filter_upwards [ae_restrict_mem hK.compact.measurableSet] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ht y hy) (norm_nonneg _)
  · have d := ((hasDerivAt_id' (0:ℝ)).mul_const ⟪v,y⟫).exp.tendsto_slope_zero_right
    simpa only [zero_add, zero_mul, one_mul, Real.exp_zero,smul_eq_mul,increment,Tilt,
      real_inner_smul_left] using d.const_mul (test K a y)

theorem distance_limit (hK : Body K) (hL : Body L)
    (h : ShiftFamily K A B p) (g : ShiftFamily L A (reflect B) q)
    (wgt : WeightIdentity K L p q) (v : E) :
    Tendsto (fun t : ℝ => t⁻¹ * ∫ x in K, (p (t • v) x - 1)^2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.increment_bound hK hL g wgt v
  have z : Tendsto (fun t : ℝ => t * C^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun t : ℝ => t * C^2) (𝓝 0) (𝓝 (0 * C^2)) from
        (continuous_id.mul continuous_const).tendsto 0) (s := Ioi 0))
  refine squeeze_zero' ?_ ?_ z
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (integral_nonneg (fun _ => sq_nonneg _))
  filter_upwards [self_mem_nhdsWithin,hC] with t ht hc
  change 0 < t at ht
  let m := h.increment_mem hK v t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc 2) ht.le)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul,← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with y hy
  rw [Real.inner_apply,hy,increment]
  field_simp

end Exit

end Matheron
