import LaplaceConvergence

/-! Local convergence of complex sections at almost every positive
depth suffices after adding any fixed positive real frequency. -/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact

theorem density_limit {F : ℕ → ℝ → ℂ} {H : ℝ → ℂ} {C : ℝ}
    (pC : 0 ≤ C) (meas : ∀ᶠ j in atTop, Measurable (F j))
    (bound : ∀ᶠ j in atTop, ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ‖F j u‖ ≤ C*(1+u))
    (lim : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun j => F j u) atTop (𝓝 (H u)))
    {w : ℕ → ℂ} {z : ℂ} (freq : Tendsto w atTop (𝓝 z)) (hr : 0 < z.re) :
    Tendsto (fun j => ∫ u in Ioi (0:ℝ), F j u * decay (w j) u) atTop
      (𝓝 (∫ u in Ioi (0:ℝ), H u * decay z u)) := by
  let v : ℂ := z/2
  have pv : 0 < v.re := by simp [v,hr]
  have lt : v.re < z.re := by simp [v]; linarith
  have late : ∀ᶠ j in atTop, v.re < (w j).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp freq).eventually (lt_mem_nhds lt)
  have int : IntegrableOn (fun u : ℝ => C*(‖decay v u‖ + ‖(u:ℂ)*decay v u‖)) (Ioi 0) :=
    ((decay_integrable pv).norm.add (laplace_linear pv).1.norm).const_mul C
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ int
  · filter_upwards [lim] with u hu
    have d : Continuous (fun q : ℂ => decay q u) := by unfold decay; fun_prop
    exact hu.mul (d.continuousAt.tendsto.comp freq)
  · filter_upwards [meas] with j mj
    exact (mj.mul (show Continuous (decay (w j)) by unfold decay; fun_prop).measurable).aestronglyMeasurable
  filter_upwards [late,bound] with j hj h
  filter_upwards [h,ae_restrict_mem measurableSet_Ioi] with u hu pu
  have p : 0 < u := pu
  have d : ‖decay (w j) u‖ ≤ ‖decay v u‖ := by
    simp only [decay,Complex.norm_exp,Real.exp_le_exp,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hj.le) p.le
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  exact (mul_le_mul hu d (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Matheron.Contact
