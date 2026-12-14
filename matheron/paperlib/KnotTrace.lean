import ExpSlopes
import Mathlib.Tactic.FieldSimp

open Filter Polynomial
open scoped Topology
namespace Matheron.Edge

/-- A real strip of heights suffices for the complex polynomial identity.
The zeros are allowed to approach the reference height from one side. -/
theorem relation_of_cluster {S : Finset ℂ} {P : ℂ → ℂ[X]} {t : ℂ}
    (h : ∃ᶠ z in 𝓝[≠] t, ∑ a ∈ S, Complex.exp (a*z)*(P a).eval z = 0) :
    ExpRelation S P := by
  let f (z : ℂ) := ∑ a ∈ S, Complex.exp (a*z)*(P a).eval z
  have df : Differentiable ℂ f := by
    unfold f
    apply Differentiable.fun_sum
    intro a _
    exact (differentiable_id.const_mul a).cexp.mul (P a).differentiable
  have an : AnalyticOnNhd ℂ f Set.univ := fun z _ => df.analyticAt z
  have e : f = fun _ => 0 :=
    an.eq_of_frequently_eq (fun _ _ => analyticAt_const) h
  exact fun z => congrFun e z

/-- At a moving endpoint with no opposite endpoint of the same slope,
the two grouped coefficients contain the same trace Q, opposite
transverse derivative terms R, and the contributions of internal knots.
If the latter have degree at most d, the trace has degree at most d. -/
theorem trace_degree {S T : Finset ℂ} {P N : ℂ → ℂ[X]} {a b c u v : ℂ}
    {Q R J K : ℂ[X]} {d : ℕ} (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hp : ExpRelation S P) (hn : ExpRelation T N) (ha : a ∈ S) (hb : b ∈ T)
    (left : P a = C u * (C (c^2)*Q - C c*R + J))
    (right : N b = C v * (C (c^2)*Q + C c*R + K))
    (hj : J.natDegree ≤ d) (hk : K.natDegree ≤ d) : Q.natDegree ≤ d := by
  have pos := separate_slopes hp a ha
  have neg := separate_slopes hn b hb
  rw [left] at pos
  rw [right] at neg
  have L := (mul_eq_zero.mp pos).resolve_left (C_ne_zero.mpr hu)
  have H := (mul_eq_zero.mp neg).resolve_left (C_ne_zero.mpr hv)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn'
  have l := congrArg (fun p : ℂ[X] => p.coeff n) L
  have r := congrArg (fun p : ℂ[X] => p.coeff n) H
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero,
    coeff_eq_zero_of_natDegree_lt (hj.trans_lt hn'),
    coeff_eq_zero_of_natDegree_lt (hk.trans_lt hn'), add_zero] at l r
  apply mul_left_cancel₀ (show (2 : ℂ) * c^2 ≠ 0 from
    mul_ne_zero (by norm_num) (pow_ne_zero _ hc))
  linear_combination l + r

end Matheron.Edge
