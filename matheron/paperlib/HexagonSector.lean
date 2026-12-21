import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a normalized ray of the affine regular hexagon, the sign
of the derivative at a zero determines the order of its crossing.
The exceptional levels have a nondegenerate quadratic part. -/
namespace Matheron.DoubleTilt.Hexagon
open Real
noncomputable section

def sector (a t : ℝ) :=
  a * cos (a*t) + (1-a) * cos ((1-a)*t) - cos t

theorem slope (a t : ℝ) :
    HasDerivAt (sector a)
      (sin t - (a^2 * sin (a*t) + (1-a)^2 * sin ((1-a)*t))) t := by
  have term (b : ℝ) :
      HasDerivAt (fun s : ℝ => b * cos (b*s)) (b * (-sin (b*t) * b)) t :=
    (((Real.hasDerivAt_cos (b*t)).comp t (hasDerivAt_const_mul b)).const_mul b)
  convert ((term a).add (term (1-a))).sub (Real.hasDerivAt_cos t) using 1 <;>
    first | rfl | ring

private theorem weighted_square {a x y : ℝ} (p : 0 < a) (q : a < 1) :
    (a^2*x + (1-a)^2*y)^2 ≤
      (a^3 + (1-a)^3) * (a*x^2 + (1-a)*y^2) := by
  have h := mul_nonneg (mul_nonneg p.le (sub_nonneg.mpr q.le))
    (sq_nonneg ((1-a)*x-a*y))
  linarith only [h]

theorem derivative_sign {a t : ℝ} (p : 0 < a) (q : a < 1)
    (root : sector a t = 0) (nz : sin t ≠ 0) :
    0 < deriv (sector a) t * sin t := by
  let x := a*t
  let y := (1-a)*t
  have ct : cos t = a * cos x + (1-a) * cos y := (sub_eq_zero.mp root).symm
  have jensen : a*(sin x)^2 + (1-a)*(sin y)^2 ≤ (sin t)^2 := by
    have d := Real.sin_sq_add_cos_sq t
    rw [ct] at d
    have h := mul_nonneg (mul_nonneg p.le (sub_nonneg.mpr q.le))
      (sq_nonneg (cos x - cos y))
    linarith only [congrArg (a * ·) (Real.sin_sq_add_cos_sq x),
      congrArg ((1-a) * ·) (Real.sin_sq_add_cos_sq y),d,h]
  have lt : a^3 + (1-a)^3 < 1 := by nlinarith [mul_pos p (sub_pos.mpr q)]
  have nonneg : 0 ≤ a^3 + (1-a)^3 :=
    add_nonneg (pow_nonneg p.le _) (pow_nonneg (sub_nonneg.mpr q.le) _)
  have bd := (weighted_square (x := sin x) (y := sin y) p q).trans
    (mul_le_mul_of_nonneg_left jensen nonneg)
  have gap := bd.trans_lt ((mul_lt_mul_of_pos_right lt (sq_pos_of_ne_zero nz)).trans_eq
    (one_mul _))
  rw [(slope a t).deriv]
  change 0 < (sin t - (a^2*sin x + (1-a)^2*sin y)) * sin t
  nlinarith only [gap,sq_nonneg (sin t - (a^2*sin x + (1-a)^2*sin y))]

theorem crossing_discriminant {a T : ℝ} (p : 0 < a) (q : a < 1) (nz : T ≠ 0) :
    0 < (-2*T*(2*a-1))^2 - 4 * (3*a*(1-a)) * (-(T^2)) := by
  have h := mul_pos (mul_pos p (sub_pos.mpr q)) (sq_pos_of_ne_zero nz)
  linarith only [h, sq_nonneg (-2*T*(2*a-1))]

end
end Matheron.DoubleTilt.Hexagon
