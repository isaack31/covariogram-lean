import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

open Filter Polynomial
open scoped Topology
noncomputable section
namespace Matheron.Edge

private def shift (v a : ℂ) (p : ℂ[X]) : ℂ[X] := p.derivative + C (a-v)*p

private theorem shift_injective {v a : ℂ} {p : ℂ[X]} (ne : a ≠ v)
    (h : shift v a p = 0) : p = 0 := by
  by_contra hp
  have e := eq_neg_of_add_eq_zero_left h
  have d := congrArg Polynomial.degree e
  rw [degree_neg, degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))] at d
  exact (degree_derivative_lt hp).ne d

/-- An identity of exponential sums with polynomial coefficients, on
the entire complex line. The index is the exponent slope itself. -/
def ExpRelation (S : Finset ℂ) (P : ℂ → ℂ[X]) : Prop :=
  ∀ z : ℂ, ∑ a ∈ S, Complex.exp (a*z)*(P a).eval z = 0

private theorem shifted {S : Finset ℂ} {P : ℂ → ℂ[X]} (h : ExpRelation S P) (v : ℂ) :
    ExpRelation S (fun a => shift v a (P a)) := by
  intro z
  have d (a : ℂ) (_ : a ∈ S) :
      HasDerivAt (fun x => Complex.exp (a*x)*(P a).eval x)
      (Complex.exp (a*z)*a*(P a).eval z + Complex.exp (a*z)*(P a).derivative.eval z) z := by
    simpa only [mul_one] using!
      (((hasDerivAt_id' z).const_mul a).cexp.mul ((P a).hasDerivAt z))
  have der := HasDerivAt.fun_sum d
  have e := funext h
  rw [e] at der
  have eq := der.unique (hasDerivAt_const z (0 : ℂ))
  calc
    _ = (∑ a ∈ S, (Complex.exp (a*z)*a*(P a).eval z +
         Complex.exp (a*z)*(P a).derivative.eval z)) -
         v * ∑ a ∈ S, Complex.exp (a*z)*(P a).eval z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      simp only [shift, eval_add, eval_mul, eval_C]
      ring
    _ = 0 := by rw [eq, h, mul_zero, sub_zero]

/-- Distinct complex exponential slopes cannot cancel each other.
Differentiation minus one chosen slope decreases the degree there
and is injective on the other polynomial coefficients. -/
theorem separate_slopes {S : Finset ℂ} {P : ℂ → ℂ[X]} (h : ExpRelation S P) :
    ∀ a ∈ S, P a = 0 := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert b S hb ih =>
    have tail (n : ℕ) (Q : ℂ → ℂ[X]) (bound : Q b = 0 ∨ (Q b).natDegree < n)
        (eq : ExpRelation (insert b S) Q) : ∀ a ∈ S, Q a = 0 := by
      induction n generalizing Q with
      | zero =>
        have vanish := bound.resolve_right (Nat.not_lt_zero _)
        apply ih
        intro z
        simpa only [Finset.sum_insert hb, vanish, eval_zero, mul_zero, zero_add] using eq z
      | succ n rec =>
        have less : shift b b (Q b) = 0 ∨ (shift b b (Q b)).natDegree < n := by
          simp only [shift, sub_self, map_zero, zero_mul, add_zero]
          rcases bound with hq | hq
          · left; rw [hq, derivative_zero]
          by_cases k : (Q b).natDegree = 0
          · exact Or.inl (derivative_of_natDegree_zero k)
          exact Or.inr (lt_of_lt_of_le (natDegree_derivative_lt k) (Nat.le_of_lt_succ hq))
        have all := rec (fun a => shift b a (Q a)) less (shifted eq b)
        exact fun a ha => shift_injective (show a ≠ b from fun e => hb (e ▸ ha)) (all a ha)
    have rest := tail ((P b).natDegree+1) P (Or.inr (Nat.lt_succ_self _)) h
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · apply Polynomial.funext
      intro z
      have zero : ∑ a ∈ S, Complex.exp (a*z)*(P a).eval z = 0 := by
        exact Finset.sum_eq_zero (fun a ha => by rw [rest a ha, eval_zero, mul_zero])
      simpa only [Finset.sum_insert hb, zero, add_zero, eval_zero,
        mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)] using h z
    · exact rest a ha

end Matheron.Edge
