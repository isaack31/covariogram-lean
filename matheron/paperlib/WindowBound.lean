import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A single integrable majorant for the inner errors and the outer
leakage in a growing Fourier window. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory

namespace Window
variable {p R x y z e ξ : ℝ}

def cost (p : ℝ) := 2 * p / (p - 1)

theorem one_le_cost (hp : 1 < p) : 1 ≤ cost p :=
  (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)

private theorem inner (hp : 1 < p) (hx : 0 ≤ x) (h : x ≤ y + z + 2 * e) :
    x ^ 2 ≤ p * y ^ 2 + cost p * z ^ 2 + 4 * cost p * e ^ 2 := by
  have b : cost p * (p - 1) = 2 * p := div_mul_cancel₀ _ (sub_pos.mpr hp).ne'
  apply (pow_le_pow_left₀ hx h 2).trans
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  linarith only [sq_nonneg ((p-1)*y-(z+2*e)),
    mul_nonneg (zero_lt_one.trans hp).le (sq_nonneg (z-2*e)),
    congrArg (· * z ^ 2) b, congrArg (· * e ^ 2) b]

def envelope (R ξ : ℝ) := (1 + (R⁻¹ * ξ)^2)⁻¹

theorem pointwise (hp : 1 < p) (hr : 0 < R) (hx : 0 ≤ x)
    (inside : |ξ| ≤ R → x ≤ y + z + 2 * e)
    (outside : R < |ξ| → |ξ| * x ≤ R * e) :
    x ^ 2 ≤ p * y ^ 2 + cost p * z ^ 2 + 8 * cost p * e ^ 2 * envelope R ξ := by
  have hc := one_le_cost hp
  have he : 0 ≤ cost p * e ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have heq : |R⁻¹ * ξ| = R⁻¹ * |ξ| := by rw [abs_mul, abs_inv, abs_of_pos hr]
  have den : 0 < 1 + (R⁻¹ * ξ)^2 := by positivity
  rcases le_or_gt |ξ| R with h|h
  · apply (inner hp hx (inside h)).trans
    apply add_le_add le_rfl
    have le : |R⁻¹ * ξ| ≤ 1 := by rw [heq, inv_mul_le_iff₀ hr, mul_one]; exact h
    have sq := pow_le_pow_left₀ (abs_nonneg _) le 2
    rw [sq_abs, one_pow] at sq
    rw [envelope, ← div_eq_mul_inv, le_div_iff₀ den]
    linarith only [mul_le_mul_of_nonneg_left sq he]
  · have le : |R⁻¹ * ξ| * x ≤ e := by
      rw [heq, mul_assoc, inv_mul_le_iff₀ hr]
      exact outside h
    have big : 1 ≤ |R⁻¹ * ξ| := by rw [heq, le_inv_mul_iff₀ hr, mul_one]; exact h.le
    have ex : x ≤ e := (le_mul_of_one_le_left hx big).trans le
    have sq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hx) le 2
    rw [mul_pow, sq_abs] at sq
    refine le_add_of_nonneg_of_le (add_nonneg
      (mul_nonneg (zero_lt_one.trans hp).le (sq_nonneg _))
      (mul_nonneg (zero_le_one.trans hc) (sq_nonneg _))) ?_
    rw [envelope, ← div_eq_mul_inv, le_div_iff₀ den]
    linarith only [sq, pow_le_pow_left₀ hx ex 2, mul_le_mul_of_nonneg_right hc (sq_nonneg e), he]

theorem integrable (hr : 0 < R) : Integrable (envelope R) :=
  integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hr.ne')

theorem integral (hr : 0 < R) : (∫ ξ, envelope R ξ) = R * Real.pi := by
  unfold envelope
  rw [Measure.integral_comp_inv_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos hr, smul_eq_mul]

end Window

end Matheron.Contact
