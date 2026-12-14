import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

namespace Matheron.Corner

/-- At opposite ends of two horizontal projections, the determinant
identity and the reflected covariogram identity imply equality of the
weighted autocorrelations. Primes mean evaluation at the opposite argument. -/
theorem weighted_products {p q a a' b c c' d : ℝ}
    (hd : d ≠ 0) (det : p*a*d = q*b*c) (cov : a'*b = c'*d) :
    p*(a*a') = q*(c*c') := by
  apply mul_right_cancel₀ hd
  linear_combination a' * det + q*c * cov

/-- Compare the value at zero displacement with the value at zero
frequency. The endpoint section volumes may differ a priori. -/
theorem remove_weights {p q u v : ℝ} (hp : p ≠ 0) (hu : u ≠ 0)
    (value : p*u = q*v) (fourier : p*u^2 = q*v^2) :
    u = v ∧ p = q := by
  have eq : u = v := by
    apply mul_left_cancel₀ (mul_ne_zero hp hu)
    linear_combination fourier - v * value
  rw [← eq] at value
  exact ⟨eq, mul_right_cancel₀ hu value⟩

end Matheron.Corner
