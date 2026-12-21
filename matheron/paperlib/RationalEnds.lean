import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Basic

/-! A strict degree drop gives the same first Laurent coefficient at
both real ends. No global exclusion of denominator zeros is needed. -/
open Filter Polynomial
open scoped Topology
noncomputable section
namespace Matheron.Boundary

theorem rational_slope {P Q : ℂ[X]} (deg : P.degree < Q.degree) :
    ∃ k : ℂ, ∀ {l : Filter ℝ}, Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0) →
      (∀ᶠ t in l, t ≠ 0) → Tendsto (fun t : ℝ => (t:ℂ) * (P.eval (t:ℂ) / Q.eval (t:ℂ))) l (𝓝 k) := by
  have d : (P*X).natDegree ≤ Q.natDegree := by
    by_cases h : P = 0
    · simp [h]
    rw [natDegree_mul_X h]
    exact natDegree_lt_natDegree h deg
  let A := Polynomial.reflect Q.natDegree (P*X)
  have nz : Q.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt deg)
  refine ⟨A.eval 0 / Q.reverse.eval 0,?_⟩
  intro l hi hn
  have h : Tendsto (fun t : ℝ => (t:ℂ)⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto 0).comp hi
  refine ((A.continuousAt.tendsto.comp h).div (Q.reverse.continuousAt.tendsto.comp h) nz).congr' ?_
  filter_upwards [hn] with t ht
  have nt := Complex.ofReal_ne_zero.mpr ht
  let : Invertible (t:ℂ) := invertibleOfNonzero nt
  have a := eval₂_reflect_mul_pow (RingHom.id ℂ) (t:ℂ) Q.natDegree (P*X) d
  have b := eval₂_reverse_mul_pow (RingHom.id ℂ) (t:ℂ) Q
  simp only [invOf_eq_inv,eval₂_id,eval_mul,eval_X] at a b
  change A.eval (t:ℂ)⁻¹ / Q.reverse.eval (t:ℂ)⁻¹ = _
  rw [← mul_div_mul_right _ _ (pow_ne_zero Q.natDegree nt),
    show A.eval (t:ℂ)⁻¹ * (t:ℂ)^Q.natDegree = _ from a,b]
  ring

/-- Only the factor multiplying the shared quotient has to converge.
Equality of the two limits is required even if one of them is zero. -/
theorem cancel_ends {P Q : ℂ[X]} (deg : P.degree < Q.degree)
    {A B f g : ℝ → ℂ} {b : ℂ} (lf : Tendsto f atTop (𝓝 b)) (lg : Tendsto g atTop (𝓝 b))
    (plus : ∀ᶠ t in atTop, A t = P.eval (t:ℂ) / Q.eval (t:ℂ) * f t)
    (minus : ∀ᶠ t in atTop, B t = P.eval (-(t:ℂ)) / Q.eval (-(t:ℂ)) * g t) :
    Tendsto (fun t : ℝ => (t:ℂ) * (A t+B t)) atTop (𝓝 0) := by
  obtain ⟨k,slope⟩ := rational_slope deg
  have p := slope tendsto_inv_atTop_zero ((eventually_gt_atTop 0).mono fun _ h => h.ne')
  have m := (slope tendsto_inv_atBot_zero
    ((eventually_lt_atBot 0).mono fun _ h => h.ne)).comp tendsto_neg_atTop_atBot
  have h := (p.mul lf).sub (m.mul lg)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [plus,minus] with t pt mt
  simp only [Function.comp_apply,pt,mt,Complex.ofReal_neg]
  ring

end Matheron.Boundary
