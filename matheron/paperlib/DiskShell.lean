import CommonBand

/-! A function vanishing at least linearly at the rim has integral
of order at most two on a shrinking annulus. Consequently the
dilation profile cannot have a simple zero there. -/
open Set MeasureTheory Metric Filter ConvexBody Matheron.Boundary Matheron.Liu
  Matheron.Mean Matheron.Spectrum Matheron.FourRays
open scoped Real RealInnerProductSpace Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Disk
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "D" => Metric.closedBall (0:X) 1

private theorem annulus {s : ℝ} (hs : 0 < s) (lt : s < 1)
    {G : X → ℝ} (int : IntegrableOn G D) {C : ℝ} (pos : 0 ≤ C)
    (bound : ∀ x : X, 0 < ‖x‖ → ‖x‖ ≤ 1 → ‖G x‖ ≤ C * (1-‖x‖)) :
    ‖(∫ x in D, G x) - ∫ x in s • D, G x‖ ≤
      C * (1-s) * (volume.real D - s^2 * volume.real D) := by
  have sub : s • D ⊆ D := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_right hs.le hx).trans lt.le
  have comp : IsCompact D := isCompact_closedBall _ _
  have ms : MeasurableSet (s • D) := (comp.image (f := fun x => s • x) (by fun_prop)).measurableSet
  have vol : volume.real (s • D) = s^2 * volume.real D := by
    rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume hs.le,
      finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hs.le _)]
    rfl
  rw [← setIntegral_sdiff ms int sub,← vol,← measureReal_sdiff sub ms comp.measure_lt_top.ne]
  refine norm_setIntegral_le_of_norm_le_const
    ((measure_mono sdiff_subset).trans_lt comp.measure_lt_top) ?_
  rintro x ⟨hx,out⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  have lo : s < ‖x‖ := by
    by_contra! h
    apply out
    refine ⟨s⁻¹ • x,?_,smul_inv_smul₀ hs.ne' x⟩
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      inv_mul_le_iff₀ hs,mul_one]
    exact h
  exact (bound x (hs.trans lo) hx).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left lo.le _) pos)

theorem no_simple_zero {F : ℝ → ℝ} {a : ℝ} (nz : a ≠ 0) (zero : F a = 0)
    (simple : deriv F a ≠ 0) {G : X → ℝ} (int : IntegrableOn G D)
    {C : ℝ} (pos : 0 ≤ C) (bound : ∀ x : X, 0 < ‖x‖ → ‖x‖ ≤ 1 → ‖G x‖ ≤ C * (1-‖x‖))
    (scale : ∀ s : ℝ, 0 < s → (∫ x in s • D, G x) = s^2 * F (s*a)) : False := by
  let f (s : ℝ) := s^2 * F (s*a)
  have f1 : f 1 = 0 := by simp [f,zero]
  have area := scale 1 one_pos
  rw [one_smul,one_mul,zero,mul_zero] at area
  have df : HasDerivAt f (deriv F a * a) 1 := by
    have d : HasDerivAt F (deriv F a) (1*a) := by
      rw [one_mul]
      exact (differentiableAt_of_deriv_ne_zero simple).hasDerivAt
    have i := hasDerivAt_id' (1:ℝ)
    have step := (i.pow 2).mul (d.comp 1 (i.mul_const a))
    simp [Function.comp_def,zero] at step
    exact step
  have small : Tendsto (slope f 1) (𝓝[<] 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have vanish : Tendsto (fun s : ℝ => C * (volume.real D - s^2 * volume.real D))
        (𝓝[<] 1) (𝓝 0) := by
      have c : Continuous (fun s : ℝ => C * (volume.real D - s^2 * volume.real D)) := by fun_prop
      simpa using c.continuousWithinAt (x := 1) (s := Iio 1) |>.tendsto
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ vanish
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with s h
    have est := annulus h.1 h.2 int pos bound
    rw [area,zero_sub,norm_neg,scale s h.1] at est
    rw [slope_def_field,f1,sub_zero,norm_div,Real.norm_eq_abs (s-1),
      abs_of_neg (sub_neg.mpr h.2),neg_sub,div_le_iff₀ (sub_pos.mpr h.2)]
    unfold f
    exact est.trans_eq (by ring)
  exact mul_ne_zero simple nz
    (tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope_left_right.mp df).1 small)

end Matheron.DoubleTilt.Disk
