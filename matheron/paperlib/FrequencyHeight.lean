import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Compare the reciprocal imaginary frequency with the depth selected
by a unit logarithmic window. -/
namespace Matheron.Contact

theorem frequency_height {c s t : ℝ} {w : ℂ} (pc : 0 < c) (gap : |t-s| ≤ 1)
    (rad : ‖w‖ = Real.exp t) (angle : Real.exp t ≤ 513*w.im) :
    c / Real.exp 1 * Real.exp (-s) ≤ c/w.im ∧
    c/w.im ≤ 513*c*Real.exp 1 * Real.exp (-s) := by
  have pi : 0 < w.im := by linarith only [Real.exp_pos t,angle]
  have up : w.im ≤ Real.exp 1 * Real.exp s := by
    rw [← Real.exp_add]
    exact (Complex.im_le_norm w).trans (rad.trans_le
      (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp gap).2])))
  have low : Real.exp s ≤ Real.exp 1 * (513*w.im) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left angle (Real.exp_pos 1).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [(abs_le.mp gap).1]
  rw [Real.exp_neg]
  constructor
  · field_simp
    linarith only [up]
  · field_simp
    linarith only [low]

end Matheron.Contact
