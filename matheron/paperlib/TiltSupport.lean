import Laplace

/-! A function supported away from the top of a tilt contributes
o(1/t). Consequently a local inequality can be used at scale 1/t. -/
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.Boundary
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {D : Set X} {u : X} {f g : X → ℝ}

def tiltedMean (D : Set X) (u : X) (f : X → ℝ) (s : ℝ) : ℝ :=
  (∫ x in D, Real.exp ⟪s • u,x⟫ * f x) / laplace D (s • u)

theorem tilted_away_pow (n : ℕ) (hD : Body D) (ig : IntegrableOn g D) {a : ℝ}
    (ha : a < hD.support 0 u) (off : ∀ x ∈ D, a < ⟪u,x⟫ → g x = 0) :
    Tendsto (fun t : ℝ => t^n * tiltedMean D u g t) atTop (𝓝 0) := by
  obtain ⟨b,ab,bh⟩ := exists_between ha
  obtain ⟨c,hc,lb⟩ := hD.laplace_lower u b bh
  let C := ∫ x in D, ‖g x‖
  have gap := sub_pos.mpr ab
  have lim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.atTop_mul_const gap)).mul_const (C / ((b-a)^n*c))
  rw [zero_mul] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  let w (x : X) := Real.exp ⟪t • u,x⟫
  have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
  have up : ‖∫ x in D, w x * g x‖ ≤ Real.exp (t*a) * C := by
    unfold C
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (ig.continuousOn_mul cw.continuousOn hD.compact).norm
        (ig.norm.const_mul (Real.exp (t*a))) hD.compact.measurableSet ?_)
    intro x hx
    change ‖w x * g x‖ ≤ Real.exp (t*a) * ‖g x‖
    by_cases h : a < ⟪u,x⟫
    · simp [off x hx h]
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ w x from (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold w
    rw [real_inner_smul_left]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_gt h) ht)
  change ‖t^n * tiltedMean D u g t‖ ≤ (t*(b-a))^n * Real.exp (-(t*(b-a))) * (C/((b-a)^n*c))
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg ht n),tiltedMean,norm_div,
    Real.norm_of_nonneg (hD.laplace_pos _).le]
  refine (mul_le_mul_of_nonneg_left (div_le_div₀ ((norm_nonneg _).trans up) up
    (mul_pos hc (Real.exp_pos _)) (lb t ht)) (pow_nonneg ht n)).trans (le_of_eq ?_)
  rw [mul_pow,show -(t*(b-a)) = t*a-t*b by ring,Real.exp_sub]
  field_simp [hc.ne',gap.ne',(Real.exp_pos (t*b)).ne']

theorem tilted_away (hD : Body D) (ig : IntegrableOn g D) {a : ℝ}
    (ha : a < hD.support 0 u) (off : ∀ x ∈ D, a < ⟪u,x⟫ → g x = 0) :
    Tendsto (fun t : ℝ => t * tiltedMean D u g t) atTop (𝓝 0) := by
  simpa only [pow_one] using tilted_away_pow 1 hD ig ha off

theorem tilted_lower_local (hD : Body D) (hi : IntegrableOn f D) (ig : IntegrableOn g D)
    {a c b : ℝ} (ha : a < hD.support 0 u) (hc : 0 < c) (hb : 0 < b)
    (low : ∀ x ∈ D, a < ⟪u,x⟫ → c * f x ≤ g x)
    (mass : ∀ᶠ t in atTop, b ≤ t * tiltedMean D u f t) :
    ∀ᶠ t in atTop, c*b/2 ≤ t * tiltedMean D u g t := by
  let r (x : X) := max (c*f x-g x) 0
  have ir : IntegrableOn r D := ((hi.const_mul c).sub ig).pos_part
  have lim := tilted_away hD ir ha (fun x hx ax => max_eq_right (sub_nonpos.mpr (low x hx ax)))
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos (mul_pos hc hb))),mass,
    eventually_ge_atTop (0:ℝ)] with t small bd ht
  have cmp : c * tiltedMean D u f t ≤ tiltedMean D u g t + tiltedMean D u r t := by
    let w (x : X) := Real.exp ⟪t • u,x⟫
    have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
    have iw := hi.continuousOn_mul cw.continuousOn hD.compact
    have jw := ig.continuousOn_mul cw.continuousOn hD.compact
    have kw := ir.continuousOn_mul cw.continuousOn hD.compact
    unfold tiltedMean
    rw [← mul_div_assoc,← add_div,← integral_const_mul,← integral_add jw kw]
    refine div_le_div_of_nonneg_right (setIntegral_mono_on (iw.const_mul c)
      (jw.add kw) hD.compact.measurableSet ?_) (hD.laplace_pos _).le
    intro x _
    change c * (w x * f x) ≤ w x * g x + w x * r x
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (le_max_left _ _)) (Real.exp_pos _).le
  change t * tiltedMean D u r t < c*b/2 at small
  linarith only [small,mul_le_mul_of_nonneg_left cmp ht,mul_le_mul_of_nonneg_left bd hc.le]

end Matheron.Boundary
