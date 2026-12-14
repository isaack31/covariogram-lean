import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Tactic.Ring

open Filter Polynomial
open scoped Topology
namespace Matheron.Edge

/-- A rational function with nonvanishing denominator has the same
finite limit at both ends of a line, if either limit exists. -/
theorem reverse_limit {P Q : ℝ[X]} {a : ℝ} (pos : ∀ t : ℝ, Q.eval t ≠ 0)
    (lim : Tendsto (fun t => P.eval t / Q.eval t) atTop (𝓝 a)) :
    Tendsto (fun t => P.eval t / Q.eval t) atBot (𝓝 a) := by
  let D := P - C a * Q
  have eq (t : ℝ) : D.eval t / Q.eval t = P.eval t / Q.eval t - a := by
    simp [D, sub_div, pos t]
  have nz : Q ≠ 0 := by
    intro h
    exact pos 0 (by rw [h, eval_zero])
  have small : Tendsto (fun t => D.eval t / Q.eval t) atTop (𝓝 0) := by
    simpa only [eq, sub_self] using lim.sub_const a
  have lt : D.degree < Q.degree := (div_tendsto_atTop_zero_iff_degree_lt nz).mp small
  have l : Tendsto (fun t => D.eval t / Q.eval t) atBot (𝓝 0) :=
    div_tendsto_atBot_zero_of_degree_lt lt
  simpa only [eq, sub_add_cancel, zero_add] using l.add_const a

/-- The two facet ratios inherit the reciprocity of the ambient transforms.
The frequency of the second ratio is the negative of the first one. -/
theorem facet_reciprocity {P Q : ℝ[X]} {a b : ℝ} {S : ℝ → ℝ}
    (pos : ∀ t : ℝ, Q.eval t ≠ 0)
    (r : Tendsto (fun t => P.eval t / Q.eval t) atTop (𝓝 a))
    (s : Tendsto S atTop (𝓝 b))
    (pair : ∀ t : ℝ, P.eval (-t) / Q.eval (-t) * S t = 1) : a * b = 1 := by
  have l := ((reverse_limit pos r).comp tendsto_neg_atTop_atBot).mul s
  apply tendsto_nhds_unique l
  simpa only [Function.comp_apply, pair] using
    (tendsto_const_nhds (f := atTop) (x := (1 : ℝ)) :
      Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))

/-- The leading terms at an asymmetric pair of opposite facets cannot
both cancel. The coefficients are ordered according to the two heights. -/
theorem no_common_cancellation {a b c d u v : ℂ} (det : a*d ≠ b*c)
    (first : a*u = b*v) (second : c*u = d*v) : u = 0 ∧ v = 0 := by
  have nz : a*d-b*c ≠ 0 := sub_ne_zero.mpr det
  constructor
  · apply (mul_eq_zero.mp (show (a*d-b*c)*u = 0 from ?_)).resolve_left nz
    calc
      _ = d*(a*u)-b*(c*u) := by ring
      _ = 0 := by rw [first, second]; ring
  · apply (mul_eq_zero.mp (show (a*d-b*c)*v = 0 from ?_)).resolve_left nz
    calc
      _ = a*(d*v)-c*(b*v) := by ring
      _ = 0 := by rw [← first, ← second]; ring

end Matheron.Edge
