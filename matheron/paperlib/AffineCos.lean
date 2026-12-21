import ChordDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination

/-! Integrals of an affine bound times the cosine. We keep the factor
t² on the integral, so that each endpoint contributes one boundary term. -/
open Real MeasureTheory Set
noncomputable section
namespace Matheron.FourRays

theorem affine_cos (a b t m c : ℝ) :
    t^2*(∫ s in a..b, cos (t*s)*(m*s+c)) =
    (t*sin (t*b)*(m*b+c)+m*cos (t*b)) - (t*sin (t*a)*(m*a+c)+m*cos (t*a)) := by
  let F (s : ℝ) := t*sin (t*s)*(m*s+c)+m*cos (t*s)
  have der (s : ℝ) (_ : s ∈ uIcc a b) :
      HasDerivAt F (t^2*(cos (t*s)*(m*s+c))) s := by
    have d := hasDerivAt_const_mul (x := s) t
    have e := (hasDerivAt_const_mul (x := s) m).add_const c
    convert ((d.sin.const_mul t).mul e).add (d.cos.const_mul m) using 1
    ring
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
      have h : Continuous (fun s : ℝ => t^2*(cos (t*s)*(m*s+c))) := by fun_prop
      exact h.intervalIntegrable _ _)]

theorem affine_lower {w : ℝ → ℝ} {a b : ℝ} (t m c : ℝ)
    (hi : IntervalIntegrable (fun s => cos (t*s)*w s) volume a b)
    (ab : a ≤ b) (h : ∀ s ∈ Icc a b, cos (t*s)*(m*s+c) ≤ cos (t*s)*w s) :
    (t*sin (t*b)*(m*b+c)+m*cos (t*b)) - (t*sin (t*a)*(m*a+c)+m*cos (t*a))
      ≤ t^2*(∫ s in a..b, cos (t*s)*w s) := by
  rw [← affine_cos]
  have cont : Continuous (fun s => cos (t*s)*(m*s+c)) := by fun_prop
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ab
    (cont.intervalIntegrable _ _) hi h) (sq_nonneg _)

end Matheron.FourRays
