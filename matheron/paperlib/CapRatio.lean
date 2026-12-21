import TiltSupport

/-! A positive mass of order at least 1/s² makes the part outside a
fixed cap negligible in relative terms. The other parameter is free. -/
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {D : Set X} {u : X} {f g : X → ℝ}

theorem tilt_order (base : Body D) (i : IntegrableOn f D) (j : IntegrableOn g D)
    {a b : ℝ} (le : ∀ x ∈ D, a * f x ≤ b * g x) (u : X) (s : ℝ) :
    a * tiltedMean D u f s ≤ b * tiltedMean D u g s := by
  let w (x : X) := Real.exp ⟪s • u,x⟫
  have c : Continuous w := Real.continuous_exp.comp (innerSL ℝ (s • u)).continuous
  rw [tiltedMean,tiltedMean,← mul_div_assoc,← mul_div_assoc,
    ← integral_const_mul,← integral_const_mul]
  refine div_le_div_of_nonneg_right (setIntegral_mono_on
    ((i.continuousOn_mul c.continuousOn base.compact).const_mul a)
    ((j.continuousOn_mul c.continuousOn base.compact).const_mul b)
    base.compact.measurableSet ?_) (base.laplace_pos _).le
  intro x hx
  change a * (w x * f x) ≤ b * (w x * g x)
  rw [mul_left_comm a,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (le x hx) (Real.exp_pos _).le

theorem cap_half (base : Body D) (i : IntegrableOn f D) {d : ℝ}
    (hd : d < base.support 0 u) {c : ℝ} (hc : 0 < c)
    (lo : ∀ s : ℝ, 2 ≤ s → c ≤ s^2 * tiltedMean D u f s) :
    ∀ᶠ s in atTop, tiltedMean D u f s ≤
      2 * tiltedMean D u ({x | d < ⟪u,x⟫}.indicator f) s := by
  let S := {x | d < ⟪u,x⟫}
  have m : MeasurableSet S := (isOpen_lt continuous_const
    (innerSL ℝ u).continuous).measurableSet
  have j := i.indicator m
  have k := i.indicator m.compl
  have away := tilted_away_pow 2 base k hd (fun x _ hx =>
    indicator_of_notMem (notMem_compl_iff.mpr hx) _)
  filter_upwards [away.eventually (gt_mem_nhds (half_pos hc)),eventually_ge_atTop (2:ℝ)]
    with s h hs
  have ps : 0 < s := by linarith
  have cmp : tiltedMean D u f s =
      tiltedMean D u (S.indicator f) s + tiltedMean D u (Sᶜ.indicator f) s := by
    let w (x : X) := Real.exp ⟪s • u,x⟫
    have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (s • u)).continuous
    unfold tiltedMean
    rw [← add_div,← integral_add (j.continuousOn_mul cw.continuousOn base.compact)
      (k.continuousOn_mul cw.continuousOn base.compact)]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [hx,w]
  change s^2 * tiltedMean D u (Sᶜ.indicator f) s < c/2 at h
  change _ ≤ 2 * tiltedMean D u (S.indicator f) s
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ps)
  linarith only [lo s hs,h,congrArg (s^2 * ·) cmp]

end Matheron.Boundary
