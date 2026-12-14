import EdgePolynomial
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Polynomial

open Filter Polynomial
open scoped Topology
namespace Matheron.Edge

/-- Faster than every inverse polynomial at the selected end of a chord. -/
def Flat (r : ℝ → ℝ) : Prop :=
  ∀ P : ℝ[X], Tendsto (fun t => P.eval t * r t) atTop (𝓝 0)

theorem flat_of_gap {r : ℝ → ℝ}
    (h : Tendsto (fun t => Real.exp t * r t) atTop (𝓝 0)) : Flat r := by
  intro P
  have H := P.tendsto_div_exp_atTop.mul h
  simpa only [← mul_assoc, div_mul_cancel₀ _ (Real.exp_pos _).ne', zero_mul] using H

private theorem eq_zero {P : ℝ[X]} (h : Tendsto P.eval atTop (𝓝 0)) : P = 0 := by
  by_cases d : 0 < P.degree
  · have H := P.tendsto_norm_atTop d (z := fun x : ℝ => x) tendsto_norm_atTop_atTop
    exact (not_tendsto_nhds_of_tendsto_atTop H _ h.norm).elim
  · have e := eq_C_of_degree_le_zero (le_of_not_gt d)
    have h' : Tendsto (fun _ : ℝ => P.coeff 0) atTop (𝓝 0) := by
      apply h.congr
      intro x
      exact (congrArg (eval x) e).trans eval_C
    exact e.trans (by rw [tendsto_nhds_unique tendsto_const_nhds h', map_zero])

/-- The two jump transforms have a common polynomial relation. If after
removing the extremal atom both remainders are flat, the quotient agrees
identically with the quotient of the atomic weights. -/
theorem atom_rigidity {P Q : ℝ[X]} {a b : ℝ} {r s : ℝ → ℝ}
    (eq : ∀ᶠ t : ℝ in atTop, P.eval t * (b + s t) = Q.eval t * (a + r t))
    (hr : Flat r) (hs : Flat s) : P * C b = Q * C a := by
  apply sub_eq_zero.mp
  apply eq_zero
  have h := (hr Q).sub (hs P)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eq] with t ht
  simp only [eval_sub, eval_mul, eval_C]
  rw [mul_add, mul_add] at ht
  exact (sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, ht, add_comm]))

/-- An isolated end atom forces every tangential reading to be the
same, including at a possible common real zero by continuity. -/
theorem constant_reading {P Q : ℝ[X]} {a b : ℝ} {r s U V : ℝ → ℝ}
    (eq : ∀ᶠ t : ℝ in atTop, P.eval t * (b + s t) = Q.eval t * (a + r t))
    (hr : Flat r) (hs : Flat s) (hQ : Q ≠ 0)
    (hu : Continuous U) (hv : Continuous V)
    (facet : ∀ t : ℝ, P.eval t * V t = Q.eval t * U t) :
    ∀ t, U t * b = V t * a := by
  have gl := atom_rigidity eq hr hs
  have hdist : Dense {t : ℝ | Q.eval t ≠ 0} := by
    exact (finite_setOfPred_isRoot hQ).countable.dense_compl (𝕜 := ℝ)
  apply funext_iff.mp
  apply Continuous.ext_on hdist (hu.mul continuous_const) (hv.mul continuous_const)
  intro x hx
  have h := congrArg (eval x) gl
  simp only [eval_mul, eval_C] at h
  change Q.eval x ≠ 0 at hx
  change U x * b = V x * a
  apply mul_left_cancel₀ hx
  rw [← mul_assoc, ← facet, mul_right_comm, h]
  ring

end Matheron.Edge
