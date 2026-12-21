import TentIntegrals

/-! Convexity estimates for the real-frequency denominators.
Integrating the secant bound avoids any truncation of the series. -/
open MeasureTheory Set
noncomputable section
namespace Matheron.Contact

private theorem exp_average (x : ℝ) :
    x*(∫ u in (0:ℝ)..1, Real.exp (x*u)) = Real.exp x-1 := by
  rw [← intervalIntegral.integral_const_mul]
  have h (u : ℝ) (_ : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun v => Real.exp (x*v)) (x*Real.exp (x*u)) u := by
    simpa only [mul_one,mul_comm] using ((hasDerivAt_id' u).const_mul x).exp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((show Continuous (fun u => x*Real.exp (x*u)) by fun_prop).intervalIntegrable _ _),
    mul_one,mul_zero,Real.exp_zero]

private theorem exp_secant {a : ℝ} (pa : 0 ≤ a) (sa : a ≤ 1) (x : ℝ) :
    Real.exp (a*x) ≤ a*Real.exp x + (1-a) := by
  have h := convexOn_exp.2 (mem_univ x) (mem_univ 0) pa (sub_nonneg.mpr sa)
    (by ring : a+(1-a)=1)
  simpa only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] using h

private theorem exp_quadratic {d x : ℝ} (pd : 0 ≤ d) (sd : d ≤ 1) (px : 0 < x) :
    Real.exp (d*x) ≤ 1+d*x+d^2*(Real.exp x-1-x) := by
  have i : IntervalIntegrable (fun t => d*Real.exp (x*t)) volume 0 1 :=
    (show Continuous (fun t => d*Real.exp (x*t)) by fun_prop).intervalIntegrable _ _
  have j := intervalIntegrable_const (μ := volume) (a := (0:ℝ)) (b := 1) (c := 1-d)
  have le := intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous (fun t => Real.exp (d*x*t)) by fun_prop).intervalIntegrable _ _) (i.add j)
    (fun t _ => by rw [mul_assoc]; exact exp_secant pd sd _)
  rw [intervalIntegral.integral_add i j,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at le
  have e := mul_le_mul_of_nonneg_left le (mul_nonneg pd px.le)
  rw [exp_average] at e
  linarith only [e,congrArg (fun r : ℝ => d^2*r) (exp_average x)]

theorem real_tent_lower {x a : ℝ} (px : 0 < x) (pa : 0 ≤ a) (sa : a ≤ 1) :
    a*(1-a)*(1-(1+x)*Real.exp (-x)) ≤
      (1-a)+a*Real.exp (-x)-Real.exp (-(x*a)) := by
  have le := exp_quadratic (sub_nonneg.mpr sa) (sub_le_self 1 pa) px
  apply le_of_mul_le_mul_left _ (Real.exp_pos x)
  have e : Real.exp x*Real.exp (-x) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have f : Real.exp x*Real.exp (-(x*a)) = Real.exp ((1-a)*x) := by
    rw [← Real.exp_add]; ring_nf
  linarith only [le,f,congrArg (fun r : ℝ => (a*(1-a)*(1+x)+a)*r) e]

theorem real_reverse_lower {x : ℝ} (px : 0 < x) :
    1-(1+x)*Real.exp (-x) ≤ x-1+Real.exp (-x) := by
  have i : IntervalIntegrable (fun t : ℝ => (Real.exp (-x)-1)*t) volume 0 1 :=
    (show Continuous (fun t : ℝ => (Real.exp (-x)-1)*t) by fun_prop).intervalIntegrable _ _
  have j := intervalIntegrable_const (μ := volume) (a := (0:ℝ)) (b := 1) (c := (1:ℝ))
  have le := intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous (fun t => Real.exp (-x*t)) by fun_prop).intervalIntegrable _ _) (i.add j)
    (fun t ht => by rw [mul_comm]; linarith only [exp_secant ht.1 ht.2 (-x)])
  rw [intervalIntegral.integral_add i j,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,integral_id] at le
  linarith only [mul_le_mul_of_nonneg_left le px.le,exp_average (-x)]

end Matheron.Contact
