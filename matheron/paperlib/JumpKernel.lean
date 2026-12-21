import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination

/-! Quadratic remainder for an oscillatory jump. The linear term will
cancel before summing, so no first-moment estimate is required. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

def kernel (x : ℝ) : ℂ := 1 - Complex.exp (x * Complex.I)

@[simp] theorem kernel_zero : kernel 0 = 0 := by simp [kernel]

theorem norm_kernel (x : ℝ) : ‖kernel x‖ ≤ 2 := by
  simpa [kernel, one_add_one_eq_two, Complex.norm_exp_ofReal_mul_I] using
    norm_sub_le (1 : ℂ) (Complex.exp (x * Complex.I))

theorem norm_kernel_sq (x : ℝ) : ‖kernel x‖ ^ 2 = 2 * (kernel x).re := by
  have h := Complex.sq_norm (Complex.exp (x * Complex.I))
  rw [Complex.norm_exp_ofReal_mul_I, Complex.normSq_apply] at h
  simp only [kernel, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  linarith

theorem re_kernel_nonneg (x : ℝ) : 0 ≤ (kernel x).re := by
  linarith [norm_kernel_sq x, sq_nonneg ‖kernel x‖]

private def remainder (x : ℝ) : ℂ :=
  if x = 0 then 1 / 2 else (kernel x + x * Complex.I) / (x : ℂ) ^ 2

private theorem scale_rem (x : ℝ) :
    (x : ℂ) ^ 2 * remainder x = kernel x + x * Complex.I := by
  by_cases hx : x = 0
  · simp [hx]
  rw [remainder, ite_eq_right hx, mul_div_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx))]

private theorem rem_error {x : ℝ} (hx : |x| ≤ 1) :
    ‖remainder x - 1 / 2‖ ≤ |x| := by
  by_cases h : x = 0
  · simp [h, remainder]
  have e : ‖(x : ℂ) * Complex.I‖ ≤ 1 := by simpa using hx
  have b := Complex.exp_bound e (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq] at b
  apply le_of_mul_le_mul_left _ (pow_pos (abs_pos.mpr h) 2)
  have he : (x : ℂ) ^ 2 * (remainder x - 1 / 2) =
      -(Complex.exp (x * Complex.I) - (1 + x * Complex.I + x ^ 2 * -1 / 2)) := by
    rw [mul_sub, scale_rem, kernel]
    ring
  have bn := congrArg (fun z : ℂ => ‖z‖) he
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_neg] at bn
  rw [bn, mul_neg_one]
  linarith [pow_pos (abs_pos.mpr h) 3]

private theorem rem_cont : ContinuousAt remainder 0 := by
  refine Metric.continuousAt_iff.mpr fun ε hε => ⟨min ε 1, by positivity, fun {x} hx => ?_⟩
  rw [Real.dist_eq, sub_zero, lt_min_iff] at hx
  rw [dist_eq_norm, show remainder 0 = 1 / 2 by simp [remainder]]
  exact (rem_error hx.2.le).trans_lt hx.1

private theorem rem_bound (x : ℝ) : ‖remainder x‖ ≤ 3 := by
  by_cases h : |x| ≤ 1
  · have H := norm_sub_norm_le (remainder x) (1 / 2)
    norm_num at H
    linarith [rem_error h]
  have b := norm_add_le (kernel x) (x * Complex.I)
  rw [← scale_rem] at b
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] at b
  apply le_of_mul_le_mul_left _ (show 0 < |x| ^ 2 by nlinarith)
  nlinarith [norm_kernel x]

def quad (d v : ℝ) : ℂ := (v : ℂ) ^ 2 * remainder (d * v)

theorem quad_bound (d v : ℝ) : ‖quad d v‖ ≤ v ^ 2 * 3 := by
  rw [quad, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (rem_bound _) (sq_nonneg _)

theorem quad_limit {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) (v : ℝ) :
    Tendsto (fun n => quad (x n) v) atTop (𝓝 ((v : ℂ) ^ 2 * (1 / 2))) := by
  have h : Tendsto (fun n => x n * v) atTop (𝓝 0) := by simpa using hx.mul_const v
  simpa only [quad, Function.comp_def, show remainder 0 = 1 / 2 by simp [remainder]] using
    (rem_cont.tendsto.comp h).const_mul ((v : ℂ) ^ 2)

theorem scale_quad (d v : ℝ) :
    (d : ℂ) ^ 2 * quad d v = kernel (d * v) + (d * v : ℝ) * Complex.I := by
  rw [quad, ← mul_assoc, ← mul_pow, ← Complex.ofReal_mul, scale_rem]

end Matheron.Contact.Jumps
