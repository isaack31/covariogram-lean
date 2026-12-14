import PWGaussian

open MeasureTheory Set Metric Filter
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ

/-- The factor on the right is continuous on compact parameter disks.
On the imaginary translate z = it its exponent is a negative multiple
of t as soon as the observation point is sufficiently far away. -/
def budget (a d t X : ℝ) (z : ℂ) : ℝ :=
  (a+d)^2*t + a*‖z‖*X + 3*‖z‖^2 * X^2 / t - 2*Real.pi*z.im*X^2

theorem phaseG_budget (a d : ℝ) {t : ℝ} (ht : 0 < t) (x ξ : E) (z : ℂ) :
    (phaseG t x ξ z).re + a * (‖ξ‖ + ‖z‖ * ‖x‖) ≤
      budget a d t ‖x‖ z + -d * ‖ξ‖ := by
  have hc : -(‖z‖ * (‖ξ‖*‖x‖)) ≤ z.re * ⟪ξ,x⟫ := by
    apply neg_le_of_abs_le
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_re_le_norm _) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) (norm_nonneg _)
  have hi : z.im^2 ≤ ‖z‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _
  rw [phaseG_re, budget]
  field_simp
  linarith only [hc, mul_le_mul_of_nonneg_right hi (sq_nonneg ‖x‖),
    sq_nonneg (z.re * ‖x‖), sq_nonneg (‖ξ‖ - 2*‖z‖*‖x‖),
    sq_nonneg (‖ξ‖ - (a+d)*t), sq_nonneg ((a+d)*t)]

def price (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℝ) :=
  R * (‖(-2 * (Real.pi : ℂ) * Complex.I)‖ * ‖(axis (E := E))‖)

theorem moved_bound {F : V → ℂ} {M R : ℝ} (m : 0 ≤ M) (r : 0 ≤ R)
    (b : ∀ v, ‖F v‖ ≤ M * Real.exp (R * ‖v‖)) (d : ℝ) {t : ℝ} (ht : 0 < t)
    (x ξ : E) (z : ℂ) :
    ‖moved F t x ξ z‖ ≤ (M * Real.exp (budget (price E R) d t ‖x‖ z)) *
      Real.exp (-d * ‖ξ‖) := by
  rw [moved, norm_mul, Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_left (rate_point m r b x ξ z) (Real.exp_pos _).le).trans
  rw [mul_left_comm, mul_assoc M, ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (phaseG_budget _ _ ht x ξ z)) m

theorem budget_far {a d t X : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (ht : 0 < t)
    (hx : a + d + 1 ≤ X) :
    budget a d t X (↑t * Complex.I) ≤ -t := by
  have hX : 1 ≤ X := by linarith
  have l : (a+d)^2 ≤ X^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have s : a * X ≤ X^2 := by nlinarith
  have p := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg X)
  have q : (a+d)^2 + a*X + 3*X^2 - 2*Real.pi*X^2 ≤ -1 := by nlinarith
  simp only [budget, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
    Complex.norm_I, mul_one, Complex.mul_I_im, Complex.ofReal_re]
  field_simp
  linarith only [q]

end Matheron.Liu
