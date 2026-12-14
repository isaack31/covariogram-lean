import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open MeasureTheory Set
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {f ρ : ℝ → ℝ} {l u k : ℝ}

/-- The two inward translates see one horizontal value. The outward
translates miss the section. Values are for the zero extension. -/
def OnInnerLobes (f ρ : ℝ → ℝ) (l u k : ℝ) : Prop :=
  ∀ s ∈ tsupport ρ, (f (l+s) = k ∧ f (l-s) = 0) ∧ (f (u-s) = k ∧ f (u+s) = 0)

private theorem paired_integral {v : ℝ → ℝ} (iv : Integrable v)
    (read : ∀ s, v s ≠ 0 → (f (l+s) = k ∧ f (l-s) = 0) ∧ (f (u-s) = k ∧ f (u+s) = 0))
    (a b c d : ℝ) :
    (∫ x, f x * (a*v (x-l) + b*v (l-x) + c*v (u-x) + d*v (x-u))) =
      (k*a + k*c) * ∫ s, v s := by
  have eq (x) : f x * (a*v (x-l) + b*v (l-x) + c*v (u-x) + d*v (x-u)) =
      (k*a)*v (x-l) + (k*c)*v (u-x) := by
    have weight {w z : ℝ} (h : w ≠ 0 → f x = z) : f x * w = z * w := by
      by_cases hw : w = 0
      · simp [hw]
      · rw [h hw]
    have L := weight (w := v (x-l)) (z := k) (fun h => by simpa using (read _ h).1.1)
    have A := weight (w := v (l-x)) (z := 0) (fun h => by simpa using (read _ h).1.2)
    have R := weight (w := v (u-x)) (z := k) (fun h => by simpa using (read _ h).2.1)
    have B := weight (w := v (x-u)) (z := 0) (fun h => by simpa using (read _ h).2.2)
    linear_combination a*L + b*A + c*R + d*B
  simp_rw [eq]
  rw [integral_add ((iv.comp_sub_right l).const_mul _) ((iv.comp_sub_left u).const_mul _),
    integral_const_mul,integral_const_mul,integral_sub_right_eq_self,
    integral_sub_left_eq_self,add_mul]

/-- Every linear combination of the two translated derivative
kernels vanishes. No bounds on the speeds of the endpoints enter. -/
theorem cancel_lobes (band : OnInnerLobes f ρ l u k) (reg : ContDiff ℝ 1 ρ)
    (supp : HasCompactSupport ρ) (a b : ℝ) :
    (∫ x, f x * (a*(deriv ρ (x-l) + deriv ρ (l-x)) +
      b*(deriv ρ (x-u) + deriv ρ (u-x)))) = 0 := by
  have i : Integrable (deriv ρ) := (reg.continuous_deriv le_rfl).integrable_of_hasCompactSupport
    supp.deriv
  have z : (∫ x, deriv ρ x) = 0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (reg.differentiable one_ne_zero x).hasDerivAt) i
    (reg.continuous.integrable_of_hasCompactSupport supp)
  have e := paired_integral i (fun s h => band s (support_deriv_subset h)) a a b b
  rw [z,mul_zero] at e
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) e
  ring

/-- At the jump the odd primitive gives two equal positive weights. -/
theorem long_lobe_mass (band : OnInnerLobes f ρ l u k) (i : Integrable ρ) :
    (∫ x, f x * ((ρ (x-l) - ρ (l-x)) - (ρ (x-u) - ρ (u-x)))) = 2*k * ∫ s, ρ s := by
  have e := paired_integral i (fun s h => band s (subset_tsupport ρ h)) 1 (-1) 1 (-1)
  rw [show (2:ℝ)*k = k*1 + k*1 by ring]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) e
  ring

end Matheron.Fibre.Modes.Horizontal
