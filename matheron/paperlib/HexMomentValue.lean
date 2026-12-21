import HexMoment
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Evaluate the transform after clearing the apparent poles. The
identities also hold on the two bounding directions and at zero. -/
open Set MeasureTheory
noncomputable section
namespace Matheron.DoubleTilt.Turn

private theorem interval_wave (t : ℂ) {h : ℝ} (ph : 0 ≤ h) :
    t * Fibre.moment (t*Complex.I) (Icc (-h) h) = 2 * Complex.sin (t*h) := by
  by_cases z : t = 0
  · simp [z]
  rw [Fibre.interval_moment (mul_ne_zero z Complex.I_ne_zero) (neg_le_self ph),
    Complex.ofReal_neg,mul_neg,show t*Complex.I*h = t*h*Complex.I by ring,← neg_mul,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  field_simp [Complex.I_ne_zero]
  ring

private theorem fold_half (g : ℝ → ℂ) (cg : Continuous g) :
    (∫ a in Icc (-(1/2:ℝ)) (1/2), g a) =
      ∫ a in Icc (0:ℝ) (1/2), g a + g (-a) := by
  have p : (0:ℝ) ≤ 1/2 := by norm_num
  have cn : Continuous (fun a => g (-a)) := cg.comp continuous_neg
  rw [integral_add cg.integrableOn_Icc cn.integrableOn_Icc,add_comm]
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (neg_le_self p),← intervalIntegral.integral_of_le p,
    ← intervalIntegral.integral_of_le p,intervalIntegral.integral_comp_neg,neg_zero,
    intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable _ _)
      (cg.intervalIntegrable _ _)]

private theorem pair_integral (b t : ℂ) :
    t * hexMoment b t =
      ∫ a in Icc (0:ℝ) (1/2), 2 * (Complex.sin (t-t*(1-b)*a) + Complex.sin (t-t*(1+b)*a)) := by
  let g (a : ℝ) := Complex.exp (b*t*a*Complex.I) * (2 * Complex.sin (t*((1-|a|:ℝ):ℂ)))
  have h : t * hexMoment b t = ∫ a in Icc (-(1/2:ℝ)) (1/2), g a := by
    rw [hexMoment,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro a ha
    have ph : 0 ≤ 1-|a| := sub_nonneg.mpr ((abs_le.mpr ha).trans (by norm_num))
    change t * hexSlice b t a = g a
    rw [hexSlice,mul_left_comm,interval_wave t ph]
  rw [h,fold_half g (by unfold g; fun_prop)]
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro a ha
  simp only [g,abs_neg,abs_of_nonneg ha.1,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_neg,mul_neg,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  rw [show t-t*(1-b)*a = t*(1-a) + b*t*a by ring,
    show t-t*(1+b)*a = t*(1-a) - b*t*a by ring,Complex.sin_add,Complex.sin_sub]
  ring

private theorem sine_piece (t w : ℂ) :
    t*w * (∫ a in Icc (0:ℝ) (1/2), Complex.sin (t-t*w*a)) =
      Complex.cos (t-t*w/2) - Complex.cos t := by
  have d (a : ℝ) : HasDerivAt (fun x : ℝ => Complex.cos (t-t*w*x))
      (t*w * Complex.sin (t-t*w*a)) a := by
    convert (((hasDerivAt_id' (a:ℂ)).const_mul (t*w)).const_sub t).ccos.comp_ofReal using 1
    ring
  have c : Continuous (fun a : ℝ => t*w * Complex.sin (t-t*w*a)) := by fun_prop
  rw [← integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by norm_num : (0:ℝ) ≤ 1/2),intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => d s) (c.intervalIntegrable _ _),Complex.ofReal_zero,mul_zero,sub_zero]
  push_cast
  rw [show t*w*(1/2) = t*w/2 by ring]

theorem hexMoment_value (b t : ℂ) :
    t^2*(1-b^2)*hexMoment b t = 2 * ((1+b)*(Complex.cos (t*(1+b)/2)-Complex.cos t) +
      (1-b)*(Complex.cos (t*(1-b)/2)-Complex.cos t)) := by
  have p := sine_piece t (1-b)
  have q := sine_piece t (1+b)
  rw [show t-t*(1-b)/2 = t*(1+b)/2 by ring] at p
  rw [show t-t*(1+b)/2 = t*(1-b)/2 by ring] at q
  have c (w : ℂ) : Continuous (fun a : ℝ => Complex.sin (t-t*w*a)) := by fun_prop
  have f := pair_integral b t
  rw [integral_const_mul,integral_add (c (1-b)).integrableOn_Icc
    (c (1+b)).integrableOn_Icc] at f
  linear_combination t*(1-b^2)*f + 2*(1+b)*p + 2*(1-b)*q

theorem hexMoment_zero (t : ℂ) :
    t^2 * hexMoment 0 t = 4 * (Complex.cos (t/2) - Complex.cos t) := by
  have h := hexMoment_value 0 t
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero,mul_one,one_mul] at h
  linear_combination h

end Matheron.DoubleTilt.Turn
