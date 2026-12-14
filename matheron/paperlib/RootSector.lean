import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Matheron.Corner

/-- A root x + iy of modulus r is small or lies in a double sector about
the imaginary axis. The translation u is the squared cutoff divided by θ. -/
private theorem one_root {θ u x y r : ℝ} (ht : 0 < θ) (ht' : θ ≤ 1/8)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hs : x^2 + y^2 = r^2)
    (h : r^2 ≤ θ*u ∨ |x| ≤ θ*r) :
    r^2/2 + u ≤ 4*u - (x^2 - y^2) ∧ |2*x*y| ≤ 4*θ*(4*u - (x^2 - y^2)) := by
  rcases h with small | sector
  · have su : θ*u ≤ u := mul_le_of_le_one_left hu (by linarith)
    have lower : r^2/2 + u ≤ 4*u - (x^2 - y^2) := by
      nlinarith [sq_nonneg y]
    refine ⟨lower, ?_⟩
    have le : |2*x*y| ≤ r^2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg (x+y)]
    refine le.trans (small.trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left lower ht.le,
      mul_nonneg ht.le hu, mul_nonneg ht.le (sq_nonneg r)]
  · have le : |x| ≤ r/8 := by nlinarith [mul_le_mul_of_nonneg_right ht' hr]
    have xx : x^2 ≤ (r/8)^2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) le 2
    have lower : r^2/2 + u ≤ 4*u - (x^2 - y^2) := by nlinarith [sq_nonneg r]
    have hy : |y| ≤ r := by nlinarith [sq_abs y, abs_nonneg y, sq_nonneg x]
    refine ⟨lower, ?_⟩
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul sector hy (abs_nonneg _) (mul_nonneg ht.le hr),
      mul_le_mul_of_nonneg_left lower ht.le, mul_nonneg ht.le hu]

/-- Simultaneous lower and angular bounds for the shifted negative second
Newton sum, expressed in real coordinates. Multiplicities are allowed. -/
theorem root_sector {ι : Type*} (s : Finset ι) (x y r : ι → ℝ) {θ u : ℝ}
    (ht : 0 < θ) (ht' : θ ≤ 1/8) (hu : 0 ≤ u)
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (hs : ∀ i ∈ s, (x i)^2 + (y i)^2 = (r i)^2)
    (h : ∀ i ∈ s, (r i)^2 ≤ θ*u ∨ |x i| ≤ θ*r i) :
    let D := 4 * (s.card : ℝ)*u - ∑ i ∈ s, ((x i)^2 - (y i)^2)
    (∑ i ∈ s, (r i)^2)/2 + s.card*u ≤ D ∧
      |∑ i ∈ s, 2*x i*y i| ≤ 4*θ*D := by
  have H := fun i hi => one_root ht ht' hu (hr i hi) (hs i hi) (h i hi)
  have changeSum :
      ∑ i ∈ s, (4*u - ((x i)^2 - (y i)^2)) =
        4 * (s.card : ℝ)*u - ∑ i ∈ s, ((x i)^2 - (y i)^2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  dsimp only
  constructor
  · have lower := Finset.sum_le_sum (s := s) (fun i hi => (H i hi).1)
    rw [changeSum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at lower
    simpa only [div_eq_mul_inv, Finset.sum_mul] using lower
  · rw [← changeSum, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (H i hi).2)

end Matheron.Corner
