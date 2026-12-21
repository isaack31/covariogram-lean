import JohnFrame
import ChordDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A four-interval estimate on the positive half of the vertical projection.
At height one the cap bound can fail, so the last interval is open on the left. -/
open Real MeasureTheory Set
noncomputable section
namespace Matheron.FourRays

private theorem rectangle {w : ℝ → ℝ} {a b k : ℝ}
    (i : IntervalIntegrable (fun y => cos (2.84*y)*w y) volume a b)
    (ab : a ≤ b) (h : ∀ y ∈ Ioc a b, cos (2.84*y)*k ≤ cos (2.84*y)*w y) :
    (sin (2.84*b)/2.84 - sin (2.84*a)/2.84)*k ≤ ∫ y in a..b, cos (2.84*y)*w y := by
  have c : Continuous (fun y : ℝ => cos (2.84*y)) := by fun_prop
  have d : Continuous (fun y : ℝ => cos (2.84*y)*k) := by fun_prop
  have cmp : (∫ y in a..b, cos (2.84*y)*k) ≤ ∫ y in a..b, cos (2.84*y)*w y := by
    rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
    exact setIntegral_mono_on (d.intervalIntegrable a b).1 i.1 measurableSet_Ioc h
  have der (s : ℝ) (_ : s ∈ uIcc a b) :
      HasDerivAt (fun x : ℝ => sin (2.84*x)/2.84) (cos (2.84*s)) s := by
    simpa only [mul_div_cancel_right₀ _ (by norm_num : (2.84:ℝ) ≠ 0)] using
      ((hasDerivAt_const_mul (x := s) (2.84:ℝ)).sin.div_const (2.84:ℝ))
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt der (c.intervalIntegrable _ _)] at cmp
  exact cmp

private theorem ends :
    (0.28:ℝ) ≤ sin 2.84 ∧ -(0.15:ℝ) ≤ sin (2.84*1.155) := by
  constructor
  · have a : 0 ≤ π-2.84 := by linarith only [pi_gt_d2]
    have b : π-2.84 ≤ 0.31 := by linarith only [pi_lt_d4]
    have c := sin_ge_sub_cube a
    rw [sin_pi_sub] at c
    nlinarith only [c,pi_gt_d2,pow_le_pow_left₀ a b 3]
  · have h := sin_le (show 0 ≤ 2.84*1.155-π by linarith only [pi_lt_d4])
    rw [sin_sub_pi] at h
    linarith only [h,pi_gt_d2]

theorem vertical_positive {w : ℝ → ℝ}
    (int : Integrable (fun y => cos (2.84*y)*w y))
    (lo : ∀ y ∈ Ioc (0:ℝ) 0.28, 0.96 ≤ w y)
    (next : ∀ y ∈ Ioc (0:ℝ) 0.555, 0.83 ≤ w y)
    (mid : ∀ y, w y ≤ 1) (hi : ∀ y, 1 < y → w y ≤ 0.42) :
    0 < ∫ y in Ioc (0:ℝ) 1.155, cos (2.84*y)*w y := by
  let f (y : ℝ) := cos (2.84*y)*w y
  have i (a b : ℝ) : IntervalIntegrable f volume a b := int.intervalIntegrable
  let q : ℝ := π/2/2.84
  have eq : 2.84*q = π/2 := by unfold q; ring
  have q0 : 0 ≤ q := by unfold q; positivity
  have q5 : q ≤ 0.555 := by linarith only [eq,pi_lt_d4]
  have q1 : q ≤ 1 := by linarith only [q5]
  have low {y : ℝ} (a : 0 ≤ y) (b : y ≤ q) : 0 ≤ cos (2.84*y) :=
    cos_nonneg_of_mem_Icc ⟨by linarith only [a,pi_pos],by linarith only [b,eq]⟩
  have cs {y : ℝ} (a : q ≤ y) (b : y ≤ 1.155) : cos (2.84*y) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith only [a,eq]) (by linarith only [b,pi_gt_d2])
  have p := rectangle (w := w) (k := 0.96) (i 0 (q/2)) (div_nonneg q0 zero_le_two)
    (fun y hy => mul_le_mul_of_nonneg_left (lo y ⟨hy.1,by linarith only [hy.2,q5]⟩)
      (low hy.1.le (hy.2.trans (half_le_self q0))))
  have r := rectangle (w := w) (k := 0.83) (i (q/2) q) (half_le_self q0)
    (fun y hy => mul_le_mul_of_nonneg_left
      (next y ⟨(div_nonneg q0 zero_le_two).trans_lt hy.1,hy.2.trans q5⟩)
      (low ((div_nonneg q0 zero_le_two).trans hy.1.le) hy.2))
  have m := rectangle (w := w) (k := 1) (i q 1) q1 (fun y hy =>
    mul_le_mul_of_nonpos_left (mid y) (cs hy.1.le (hy.2.trans (by norm_num))))
  have n := rectangle (w := w) (k := 0.42) (i 1 1.155) (by norm_num) (fun y hy =>
    mul_le_mul_of_nonpos_left (hi y hy.1) (cs (q1.trans hy.1.le) hy.2))
  have sm : 0.7 ≤ sin (2.84*(q/2)) := by
    rw [show 2.84*(q/2) = π/4 by linarith only [eq],sin_pi_div_four]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg (2:ℝ)]
  rw [mul_zero,sin_zero] at p
  rw [eq,sin_pi_div_two] at r
  rw [eq,sin_pi_div_two,mul_one,mul_one] at m
  rw [mul_one] at n
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1.155)]
  change 0 < ∫ s in (0:ℝ)..1.155, f s
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 1) (i 1 1.155),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 q) (i q 1),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 (q/2)) (i (q/2) q)]
  unfold f
  have div (x : ℝ) : x/2.84 = 25*x/71 := by ring
  simp only [div] at p r m n
  linarith only [p,r,m,n,sm,ends.1,ends.2]

end Matheron.FourRays
