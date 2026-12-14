import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Filter Polynomial
open scoped Topology
namespace Matheron.Edge

/-- An exponential with nonzero slope cannot agree with a ratio of
polynomials on a set with an accumulation point. We allow both
polynomials to vanish at the accumulation point. -/
theorem exponential_identity {P Q : ℂ[X]} {a b t : ℂ} (ha : a ≠ 0)
    (eq : ∃ᶠ z in 𝓝[≠] t, Complex.exp (a*z+b) * P.eval z = Q.eval z) :
    P = 0 ∧ Q = 0 := by
  let f (z : ℂ) := Complex.exp (a*z+b) * P.eval z
  have der (z : ℂ) : HasDerivAt f (Complex.exp (a*z+b)*a*P.eval z +
      Complex.exp (a*z+b)*P.derivative.eval z) z := by
    simpa only [one_mul, mul_one] using!
      ((((hasDerivAt_id' z).const_mul a).add_const b).cexp.mul (P.hasDerivAt z))
  have an : AnalyticOnNhd ℂ f Set.univ :=
    fun z _ => (show Differentiable ℂ f from fun x => (der x).differentiableAt).analyticAt z
  have h : f = fun z => Q.eval z :=
    an.eq_of_frequently_eq (fun z _ => Q.differentiable.analyticAt z) eq
  have vals (z : ℂ) : Complex.exp (a*z+b)*P.eval z = Q.eval z := congrFun h z
  by_cases hp : P = 0
  · exact ⟨hp, Polynomial.funext fun z => by simpa [hp] using (vals z).symm⟩
  have hq : Q ≠ 0 := by
    intro hq
    apply hp
    apply Polynomial.funext
    intro z
    simpa [hq, Complex.exp_ne_zero] using vals z
  have alg : C a * (P*Q) = P * Q.derivative - P.derivative * Q := by
    apply Polynomial.funext
    intro z
    have H := der z
    rw [h] at H
    have Hd := H.unique (Q.hasDerivAt z)
    simp only [eval_mul, eval_C, eval_sub]
    rw [← vals z, ← Hd]
    ring
  have lt : (P * Q.derivative - P.derivative * Q).degree < (P*Q).degree := by
    apply lt_of_le_of_lt (degree_sub_le _ _)
    rw [degree_mul, degree_mul, degree_mul]
    exact max_lt (WithBot.add_lt_add_left (degree_ne_bot.mpr hp) (degree_derivative_lt hq))
      (WithBot.add_lt_add_right (degree_ne_bot.mpr hq) (degree_derivative_lt hp))
  rw [← alg, degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ha)] at lt
  exact (lt_irrefl _ lt).elim

/-- At the two distinct zeros of a quadratic primitive the two
values of its derivative add to zero. -/
theorem endpoint_derivatives {a b u v w : ℂ} (ne : a ≠ b)
    (ha : u + v*a + w*a^2 = 0) (hb : u + v*b + w*b^2 = 0) :
    (v + 2*w*a) + (v + 2*w*b) = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination 2 * ha - 2 * hb

noncomputable section

/-- Write a quadratic weight in the basis (∂ₛ + c)(1,s,s²). For c ≠ 0
this upper triangular change of basis is invertible. -/
def weight (c u v w s : ℂ) : ℂ :=
  v + 2*w*s + c*(u + v*s + w*s^2)

private theorem chord_integral (c u v w : ℂ) (l r : ℝ) :
    (∫ s : ℝ in l..r, Complex.exp (c*s) * weight c u v w s) =
      Complex.exp (c*r) * (u + v*r + w*(r : ℂ)^2) -
      Complex.exp (c*l) * (u + v*l + w*(l : ℂ)^2) := by
  let f (z : ℂ) := Complex.exp (c*z) * (u + v*z + w*z^2)
  have der (z : ℂ) : HasDerivAt f (Complex.exp (c*z) * weight c u v w z) z := by
    have d := hasDerivAt_id' z
    have H := (d.const_mul c).cexp.mul
      (((d.const_mul v).const_add u).add ((d.pow 2).const_mul w))
    convert H using 1
    unfold weight
    norm_num
    ring
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => f s)
  · exact fun s _ => (der s).comp_ofReal
  · apply Continuous.intervalIntegrable
    unfold weight
    fun_prop

/-- On an open strip with different endpoint slopes, vanishing on
every chord forces opposite values at the endpoints of the central
chord. This excludes a positive quadratic density there. -/
theorem moving_chords {U V W : ℂ[X]} {c : ℂ} {a b l r : ℝ} (hc : c ≠ 0)
    (slopes : a ≠ b) (width : l ≠ r)
    (zero : ∀ᶠ t : ℝ in 𝓝 0,
      (∫ s : ℝ in (a*t+l)..(b*t+r), Complex.exp (c*s) *
        weight c (U.eval t) (V.eval t) (W.eval t) s) = 0) :
    weight c (U.eval 0) (V.eval 0) (W.eval 0) l +
    weight c (U.eval 0) (V.eval 0) (W.eval 0) r = 0 := by
  let E (m d : ℝ) := U + V*(C (m : ℂ)*X + C (d : ℂ)) +
    W*(C (m : ℂ)*X + C (d : ℂ))^2
  have move : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)).tendsto_nhdsWithin
        (t := ({((0 : ℝ) : ℂ)} : Set ℂ)ᶜ) (fun x hx => by simpa using hx)
  have freq : ∃ᶠ z : ℂ in 𝓝[≠] 0,
      Complex.exp (c*((b : ℂ)-a)*z + c*((r : ℂ)-l)) * (E b r).eval z =
      (E a l).eval z := by
    intro no
    suffices h : ∀ᶠ _ : ℝ in 𝓝[≠] 0, False by exact h.exists.choose_spec
    filter_upwards [move.eventually no, zero.filter_mono nhdsWithin_le_nhds] with x hn hz
    apply hn
    rw [chord_integral, sub_eq_zero] at hz
    simp only [E, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    apply mul_left_cancel₀ (Complex.exp_ne_zero (c*((a : ℂ)*x+l)))
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast at hz
    rw [show c*((a : ℂ)*x+l) + (c*((b : ℂ)-a)*x+c*((r : ℂ)-l)) =
      c*((b : ℂ)*x+r) by ring]
    exact hz
  have ne : c*((b : ℂ)-a) ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr (by exact_mod_cast slopes.symm))
  obtain ⟨hr,hl⟩ := exponential_identity ne freq
  have L := congrArg (eval 0) hl
  have R := congrArg (eval 0) hr
  simp only [E, eval_add, eval_mul, eval_pow, eval_C, eval_X, mul_zero,
    zero_add, eval_zero] at L R
  unfold weight
  rw [L, R, mul_zero, add_zero, add_zero]
  exact endpoint_derivatives (by exact_mod_cast width) L R

end

end Matheron.Edge
