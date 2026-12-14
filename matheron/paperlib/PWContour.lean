import ShiftProducts

open MeasureTheory Set Metric Filter
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Domination on each bounded parameter disk suffices to move a real
line of integration. Cauchy's estimate provides the derivative bound. -/
theorem integral_const_of_translate (G : E → ℂ → ℂ)
    (hc : Continuous (Function.uncurry G)) (hd : ∀ x, Differentiable ℂ (G x))
    (hm : ∀ R : ℝ, ∃ b : E → ℝ, Integrable b ∧ ∀ x z, ‖z‖ ≤ R → ‖G x z‖ ≤ b x)
    (hreal : ∀ t : ℝ, (∫ x, G x t) = ∫ x, G x 0) (z : ℂ) :
    (∫ x, G x z) = ∫ x, G x 0 := by
  let I := fun w => ∫ x, G x w
  have diff : Differentiable ℂ I := by
    intro w
    obtain ⟨b,hb,bd⟩ := hm (‖w‖ + 2)
    have meas (v : ℂ) : AEStronglyMeasurable (fun x => G x v) volume :=
      (hc.comp (continuous_id.prodMk (continuous_const (y := v)))).aestronglyMeasurable
    have int : Integrable (fun x => G x w) :=
      hb.mono' (meas w) (.of_forall fun x => bd x w (by linarith))
    have md : AEStronglyMeasurable (fun x => deriv (G x) w) volume :=
      ((measurable_deriv_with_param hc).comp
        (measurable_id.prodMk (measurable_const (a := w)))).aestronglyMeasurable
    have bound : ∀ᵐ x ∂volume, ∀ v ∈ closedBall w 1, ‖deriv (G x) v‖ ≤ b x := by
      filter_upwards with x v hv
      have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (f := G x) (c := v) (C := b x) zero_lt_one (hd x).diffContOnCl
      rw [div_one] at hh
      apply hh
      intro y hy
      apply bd
      have h := dist_triangle y v w
      rw [mem_sphere] at hy
      rw [mem_closedBall] at hv
      have ht := dist_triangle y w 0
      rw [dist_zero_right, dist_zero_right] at ht
      linarith
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u x => G x u) (F' := fun u x => deriv (G x) u)
      (closedBall_mem_nhds w zero_lt_one) (.of_forall meas) int md bound hb
      (.of_forall fun x v _ => (hd x v).hasDerivAt)).2.differentiableAt
  have tr : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt, ?_⟩
    exact eventually_nhdsWithin_iff.mpr (.of_forall fun t ht => Complex.ofReal_ne_zero.mpr ht)
  have he : I = fun _ => I 0 :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr diff).eq_of_frequently_eq
      analyticOnNhd_const (tr.frequently (Eventually.of_forall hreal).frequently)
  exact congrFun he z

theorem exp_weight_integrable {d : ℝ} (hd : (Module.finrank ℝ E : ℝ) < d) :
    Integrable (fun ξ : E => Real.exp (-d * ‖ξ‖)) := by
  refine (integrable_one_add_norm hd (μ := (volume : Measure E))).mono'
    (by fun_prop) (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  rw [mul_comm]
  exact mul_le_mul_of_nonpos_right
    (by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ‖ξ‖ by positivity)])
    (by have h : 0 ≤ d := (Nat.cast_nonneg _).trans hd.le; linarith)

end Matheron.Liu
