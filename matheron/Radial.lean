import Scaling
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-! Removing the smooth radial weight. We need boundary limits only
for smooth cutoffs supported strictly inside (0,1), at centre zero.
Each test and cutoff is held fixed as the scale tends to infinity. -/

abbrev Cutoff := ContDiffBump ((1 : ℝ) / 2)

def mass (b : Cutoff) : ℝ := ∫ r in (0 : ℝ)..1, b r

theorem mass_le_one (b : Cutoff) : mass b ≤ 1 := by
  calc
    mass b ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one (b.continuous.intervalIntegrable _ _)
        intervalIntegrable_const (fun _ _ => b.le_one)
    _ = 1 := by simp

/-- Smooth cutoffs supported away from both endpoints have masses
arbitrarily close to one. The inner plateau has length 1 − 2δ. -/
theorem cutoff_near_one {ε : ℝ} (pos : 0 < ε) :
    ∃ b : Cutoff, b.rOut < 1 / 2 ∧ 1 - mass b < ε := by
  obtain ⟨δ, hd, small⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1/2)
    (half_pos pos))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp small
  let b : Cutoff := ⟨1/2 - δ, 1/2 - δ/2, by linarith, by linarith⟩
  have ord : δ ≤ 1 - δ := by linarith
  have plateau : (∫ r in δ..(1-δ), b r) = 1 - 2*δ := by
    calc
      _ = ∫ _ in δ..(1-δ), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le ord] at hr
        apply b.one_of_mem_closedBall
        rw [mem_closedBall, Real.dist_eq]
        change |r - 1/2| ≤ 1/2 - δ
        exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have low : 1 - 2*δ ≤ mass b := by
    rw [← plateau]
    exact intervalIntegral.integral_mono_interval hd.le ord (by linarith : 1-δ ≤ 1)
      (Eventually.of_forall fun _ => b.nonneg) (b.continuous.intervalIntegrable _ _)
  exact ⟨b, show (1 : ℝ)/2 - δ/2 < 1/2 by linarith, by linarith⟩

/-- Directional derivative averaged radially against the cutoff. -/
def radialMean (D : C(E, E)) (b : Cutoff) (t : ℝ) : C(E, ℝ) :=
  ⟨fun u => ∫ r in (0 : ℝ)..1, b r * ⟪D (t • (r • u)), u⟫,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u r => b r * ⟪D (t • (r • u)), u⟫)
      ((b.continuous.comp continuous_snd).mul
        ((D.continuous.comp (continuous_const.smul (continuous_snd.smul continuous_fst))).inner
          continuous_fst)) 0 1⟩

variable {ζ : C(E, ℝ)} {D : C(E, E)}
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem radial_primitive (deriv : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    {t : ℝ} (ht : 0 < t) (u : E) :
    (∫ r in (0 : ℝ)..1, ⟪D (t • (r • u)), u⟫) = rescale ζ 0 t u := by
  let f := fun r : ℝ => rescale ζ 0 t (r • u)
  have diff (r : ℝ) : HasDerivAt f ⟪D (t • (r • u)), u⟫ r := by
    have line : HasDerivAt (fun s : ℝ => t • (s • u)) (t • u) r := by
      have h := ((hasDerivAt_id' r).smul_const u).const_smul t
      rw [one_smul] at h
      exact h
    have d := (((deriv _).comp_hasDerivAt r line).sub_const (ζ 0)).const_mul t⁻¹
    change HasDerivAt (fun s : ℝ => t⁻¹ * (ζ (t • (s • u)) - ζ 0) - ⟪(0 : E), s • u⟫) _ r
    simp only [inner_zero_left, sub_zero]
    change HasDerivAt _ (t⁻¹ * ⟪D (t • (r • u)), t • u⟫) r at d
    rw [inner_smul_right, inv_mul_cancel_left₀ ht.ne'] at d
    exact d
  have ct : Continuous (fun r : ℝ => ⟪D (t • (r • u)), u⟫) :=
    (D.continuous.comp (continuous_const.smul (continuous_id.smul continuous_const))).inner
      continuous_const
  have zero : f 0 = 0 := by
    change t⁻¹ * (ζ (t • ((0 : ℝ) • u)) - ζ 0) - ⟪(0 : E), (0 : ℝ) • u⟫ = 0
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => diff r)
    (ct.intervalIntegrable _ _), zero, sub_zero]
  simp only [f, one_smul]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem radial_error (deriv : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    {R : ℝ} (bound : ∀ x, ‖D x‖ ≤ R) (b : Cutoff) {t : ℝ} (ht : 0 < t)
    (u : E) (hu : ‖u‖ = 1) :
    |rescale ζ 0 t u - radialMean D b t u| ≤ R * (1 - mass b) := by
  let f := fun r : ℝ => ⟪D (t • (r • u)), u⟫
  have cf : Continuous f :=
    (D.continuous.comp (continuous_const.smul (continuous_id.smul continuous_const))).inner
      continuous_const
  rw [← radial_primitive deriv ht]
  change |(∫ r in (0 : ℝ)..1, f r) - ∫ r in (0 : ℝ)..1, b r * f r| ≤ _
  have prod : IntervalIntegrable (fun r => b r * f r) volume 0 1 :=
    (b.continuous.mul cf).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (cf.intervalIntegrable _ _) prod, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ r in (0 : ℝ)..1, R * (1 - b r) := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
        ((continuous_const.mul (continuous_const.sub b.continuous)).intervalIntegrable _ _)
      filter_upwards with r _
      change ‖f r - b r * f r‖ ≤ R * (1 - b r)
      rw [← one_sub_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr b.le_one),
        mul_comm R]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr b.le_one)
      have cs := norm_inner_le_norm (𝕜 := ℝ) (D (t • (r • u))) u
      rw [hu, mul_one] at cs
      exact cs.trans (bound _)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const (b.continuous.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, one_smul, mass]

variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Tests of radial derivatives at centre zero, without any endpoint
contribution. The bump need not have unit mass. -/
def SmoothTests (hK : Body K) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : C(E, E)) : Prop :=
  ∀ b : Cutoff, b.rOut < 1 / 2 → ∀ ψ : C(E, ℝ), Antisymmetric ψ →
    Tendsto (fun t : ℝ => areaTest ν (ψ * radialMean D b t)) atTop
      (𝓝 (mass b * areaTest μ (ψ * hK.support 0)))

private def absTest (ψ : C(E, ℝ)) : C(E, ℝ) := ⟨fun u => |ψ u|, ψ.continuous.abs⟩

private theorem tested_error (ν : Measure E) [IsFiniteMeasure ν]
    (ψ f g : C(E, ℝ)) {r : ℝ} (bd : ∀ u, ‖u‖ = 1 → |f u - g u| ≤ r) :
    |areaTest ν (ψ * f) - areaTest ν (ψ * g)| ≤ r * areaTest ν (absTest ψ) := by
  have h (u : E) (hu : u ∈ sphere (0 : E) 1) :
      |(ψ * f - ψ * g) u| ≤ (r • absTest ψ) u := by
    change |ψ u * f u - ψ u * g u| ≤ r * |ψ u|
    rw [← mul_sub, abs_mul, mul_comm r]
    exact mul_le_mul_of_nonneg_left (bd u (by simpa [mem_sphere] using hu)) (abs_nonneg _)
  rw [← map_sub, ← smul_eq_mul r, ← map_smul]
  apply abs_le.mpr
  constructor
  · rw [← map_neg]
    apply area_mono
    exact fun u hu => (abs_le.mp (h u hu)).1
  · exact area_mono ν fun u hu => (abs_le.mp (h u hu)).2

/-- A fixed cutoff is chosen before taking the large-scale limit.
Only the error estimate needs to hold uniformly in the scale. -/
private theorem remove_cutoff {f : ℝ → ℝ} {g : Cutoff → ℝ → ℝ} {m R : ℝ}
    (conv : ∀ b : Cutoff, b.rOut < 1/2 → Tendsto (g b) atTop (𝓝 (mass b * m)))
    (err : ∀ b : Cutoff, ∀ t : ℝ, 0 < t → |f t - g b t| ≤ (1 - mass b) * R) :
    Tendsto f atTop (𝓝 m) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  let C := |R| + |m| + 1
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨b, hb, small⟩ := cutoff_near_one (div_pos (half_pos pos) cp)
  have size := (lt_div_iff₀ cp).mp small
  have hp := sub_nonneg.mpr (mass_le_one b)
  filter_upwards [Metric.tendsto_nhds.mp (conv b hb) (ε/2) (half_pos pos),
    eventually_gt_atTop (0 : ℝ)] with t near ht
  have last : dist (mass b * m) m = (1 - mass b) * |m| := by
    rw [dist_comm, Real.dist_eq, ← one_sub_mul, abs_mul, abs_of_nonneg hp]
  have first : dist (f t) (g b t) ≤ (1 - mass b) * |R| :=
    (err b t ht).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp)
  apply lt_of_le_of_lt (dist_triangle (f t) (g b t) m)
  have tri := dist_triangle (g b t) (mass b * m) m
  unfold C at size
  linarith only [tri, near, first, last, size, hp]


/-- The uniform radial weight is recovered from the interior cutoffs.
In particular, no regularity of the limiting boundary measure is used. -/
theorem SmoothTests.limit_zero (hK : Body K) (inside : ∀ x, D x ∈ K)
    (deriv : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    (tests : SmoothTests hK μ ν D) (ψ : C(E, ℝ)) (odd : Antisymmetric ψ) :
    Tendsto (fun t : ℝ => areaTest ν (ψ * rescale ζ 0 t)) atTop
      (𝓝 (areaTest μ (ψ * hK.support 0))) := by
  obtain ⟨R, bound⟩ := hK.compact.exists_bound_of_continuousOn
    (continuous_id (X := E)).continuousOn
  apply remove_cutoff (g := fun b t => areaTest ν (ψ * radialMean D b t))
    (R := R * areaTest ν (absTest ψ)) (fun b hb => tests b hb ψ odd)
  intro b t ht
  rw [← mul_assoc, mul_comm (1 - mass b) R]
  exact tested_error ν _ _ _ (radial_error deriv (fun x => bound _ (inside x)) b ht)

/-- Move the centre only after passing to the limit. The correction
integrates equally on both sides by the even part of the measures. -/
theorem exitTests_of_zero (hK : Body K) (ev : EvenTests μ ν)
    (zero : ∀ ψ : C(E, ℝ), Antisymmetric ψ →
      Tendsto (fun t : ℝ => areaTest ν (ψ * rescale ζ 0 t)) atTop
        (𝓝 (areaTest μ (ψ * hK.support 0)))) : ExitTests hK μ ν ζ := by
  intro c ψ odd
  have shift (t : ℝ) : rescale ζ c t = rescale ζ 0 t - coordinate c := by
    ext x
    change t⁻¹ * (ζ (t • x) - ζ 0) - ⟪c, x⟫ =
      t⁻¹ * (ζ (t • x) - ζ 0) - ⟪(0 : E), x⟫ - ⟪x, c⟫
    rw [inner_zero_left, sub_zero, real_inner_comm]
  have same := ev (ψ * coordinate c) (by
    intro x _
    change ψ (-x) * ⟪-x, c⟫ = ψ x * ⟪x, c⟫
    rw [odd, inner_neg_left, neg_mul_neg])
  have e := hK.support_shift 1 c
  rw [one_smul, one_smul] at e
  rw [e, mul_sub, map_sub, same]
  apply ((zero ψ odd).sub_const (areaTest ν (ψ * coordinate c))).congr'
  filter_upwards with t
  rw [shift, mul_sub, map_sub]

theorem SmoothTests.exitTests (hK : Body K) (inside : ∀ x, D x ∈ K)
    (deriv : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    (tests : SmoothTests hK μ ν D) (ev : EvenTests μ ν) : ExitTests hK μ ν ζ :=
  exitTests_of_zero hK ev (tests.limit_zero hK inside deriv)

end Matheron
