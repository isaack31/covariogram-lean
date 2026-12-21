import LaplaceHinges
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A logarithmic region where all the normalized tent transforms
have strictly positive real part. -/
noncomputable section
namespace Matheron.Contact

def LogRegion (z : ℂ) : Prop :=
  2 ≤ z.re ∧ 1 + Real.log (4*(1+‖z‖)) ≤ z.re

variable {z : ℂ}

theorem LogRegion.pos (hz : LogRegion z) : 0 < z.re := by linarith [hz.1]

theorem LogRegion.decay_bound (hz : LogRegion z) :
    4*(1+‖z‖)*Real.exp (1-z.re) ≤ 1 := by
  rw [← Real.exp_log (by positivity : 0 < 4*(1+‖z‖)),← Real.exp_add,Real.exp_le_one_iff]
  linarith [hz.2]

theorem norm_decay (z : ℂ) (t : ℝ) : ‖decay z t‖ = Real.exp (-(z.re*t)) := by
  simp [decay,Complex.norm_exp,Complex.mul_re]

theorem decay_real (x t : ℝ) : decay x t = ↑(Real.exp (-(x*t))) := by
  simp [decay,Complex.ofReal_exp]

private theorem exp_diff (z : ℂ) (pz : 0 < z.re) (ha : a ≤ 1) (le : z.re-1 ≤ a*z.re) :
    ‖decay z 1 - decay z a‖ ≤ (1-a)*‖z‖*Real.exp (1-z.re) := by
  have nz : z ≠ 0 := by intro e; simp [e] at pz
  have m : ‖∫ t in a..1, decay z t‖ ≤ Real.exp (1-z.re) * |1-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le ha] at ht
    rw [norm_decay,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left ht.1.le pz.le]
  unfold decay at m ⊢
  rw [integral_exp_mul_complex (neg_ne_zero.mpr nz),norm_div,norm_neg,
    div_le_iff₀ (norm_pos_iff.mpr nz),abs_of_nonneg (sub_nonneg.mpr ha)] at m
  exact m.trans_eq (by ring)

end Matheron.Contact
