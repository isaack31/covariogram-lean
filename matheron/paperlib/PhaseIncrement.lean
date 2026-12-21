import JumpKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Slope

/-! Replace the oscillatory integral on a mesh cell by a difference
of endpoint values times the reciprocal secant slope. No derivative of
the phase is needed. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Matheron.Contact.Oscillation

open Jumps

def E (x : ℝ) : ℂ := Complex.exp (↑(-x) * Complex.I)

@[simp] theorem norm_E (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem E_sub (x y : ℝ) : E y - E x = -kernel (x-y) * E x := by
  rw [kernel, neg_sub, sub_mul, one_mul, E, E, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  rw [show x-y + -x = -y by ring]

theorem E_lipschitz (x y : ℝ) : ‖E y - E x‖ ≤ 2 * |y-x| := by
  rw [E_sub, norm_mul, norm_E, mul_one, norm_neg, abs_sub_comm y x]
  by_cases h : |x-y| ≤ 1
  · have hs : ‖((x-y:ℝ):ℂ) * Complex.I‖ ≤ 1 := by
      rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [kernel, norm_sub_rev]
    simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using
      Complex.norm_exp_sub_one_le hs
  exact (norm_kernel _).trans (by linarith)

theorem E_linear (x y : ℝ) :
    ‖E y - E x - ↑(y-x : ℝ) * (-Complex.I) * E x‖ ≤ 3 * |y-x|^2 := by
  have e : E y - E x - ↑(y-x : ℝ) * (-Complex.I) * E x =
      -(↑(x-y : ℝ) ^ 2 * quad (x-y) 1) * E x := by
    rw [E_sub, scale_quad, mul_one]
    push_cast
    ring
  rw [e, norm_mul, norm_E, mul_one, norm_neg, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm y x]
  have h := quad_bound (x-y) 1
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg |x-y|)]

variable {ψ : ℝ → ℝ} {a b : ℝ}

def integral (ψ : ℝ → ℝ) (a b : ℝ) :=
  -Complex.I * ∫ u in a..b, E (ψ u)

theorem integrable (m : Measurable ψ) (x y : ℝ) :
    IntervalIntegrable (fun u => E (ψ u)) volume x y := by
  rw [intervalIntegrable_iff]
  apply (intervalIntegrable_iff.mp (intervalIntegrable_const (a := x) (b := y)
    (μ := volume) (c := (1:ℝ)))).mono'
  · exact ((Complex.continuous_ofReal.measurable.comp m.neg).mul
      measurable_const).cexp.aestronglyMeasurable
  · exact Eventually.of_forall fun u => (norm_E _).le

theorem cell (m : Measurable ψ) (h : a < b) (ne : ψ b - ψ a ≠ 0)
    (mono : ∀ x ∈ Icc a b, |ψ x - ψ a| ≤ |ψ b - ψ a|) :
    ‖integral ψ a b - ↑((b-a)/(ψ b-ψ a) : ℝ) * (E (ψ b) - E (ψ a))‖ ≤
      5 * (b-a) * |ψ b-ψ a| := by
  let q := (b-a)/(ψ b-ψ a)
  have f : ‖(∫ u in a..b, E (ψ u)) - ↑(b-a:ℝ) * E (ψ a)‖ ≤
      2 * |ψ b-ψ a| * (b-a) := by
    rw [← Complex.real_smul, ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub (integrable m _ _) intervalIntegrable_const,
      intervalIntegral.integral_of_le h.le, ← Real.volume_real_Ioc_of_le h.le]
    exact norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun x hx =>
      (E_lipschitz _ _).trans
        (mul_le_mul_of_nonneg_left (mono x (Ioc_subset_Icc_self hx)) (by norm_num))
  have g : ‖(q:ℂ) * (E (ψ b) - E (ψ a) - ↑(ψ b-ψ a:ℝ) * (-Complex.I) * E (ψ a))‖ ≤
      3 * (b-a) * |ψ b-ψ a| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (E_linear _ _) (abs_nonneg _)).trans ?_
    rw [show |q| = (b-a) / |ψ b-ψ a| by unfold q; rw [abs_div, abs_of_pos (sub_pos.mpr h)]]
    have p := abs_pos.mpr ne
    exact le_of_eq (by field_simp)
  have e : integral ψ a b - (q : ℂ) * (E (ψ b) - E (ψ a)) =
      -Complex.I * ((∫ u in a..b, E (ψ u)) - ↑(b-a:ℝ) * E (ψ a)) -
      (q:ℂ) * (E (ψ b) - E (ψ a) - ↑(ψ b-ψ a:ℝ) * (-Complex.I) * E (ψ a)) := by
    have mul : (q:ℂ) * ↑(ψ b-ψ a:ℝ) = ↑(b-a:ℝ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ ne]
    unfold integral
    linear_combination (Complex.I * E (ψ a)) * mul
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  linarith only [f,g]

end Matheron.Contact.Oscillation
