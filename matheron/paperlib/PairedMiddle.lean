import SixthDifferences
import Mathlib.MeasureTheory.Group.Integral

/-! A half-period translation turns the mean of two middle integrals into
a signed second difference whose integral is zero. -/
open Set Filter MeasureTheory Real Matheron.Contact.Oscillation
noncomputable section
namespace Matheron.Contact.Tangential

def oscillate (f : ℝ → ℝ) (x : ℝ) := E x * (f x:ℂ)

def middle (f : ℝ → ℝ) (a b : ℝ) : ℂ :=
  ((∫ x in a..b, oscillate f x) + ∫ x in a+π..b-π, oscillate f x) / 2

def stepDiff (f : ℝ → ℝ) (a b : ℝ) :=
  (Ioc a (b-π)).indicator (fun x => f x - f (x+π))

def jumpDiff (g : ℝ → ℝ) (x : ℝ) := g x - g (x-π)

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem oscillate_integrable (i : Integrable f) : Integrable (oscillate f) :=
  Integrable.bdd_mul i.ofReal (show Continuous E by unfold E; fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun x => (norm_E x).le)

theorem step_integrable (i : Integrable f) (a b : ℝ) : Integrable (stepDiff f a b) :=
  (i.sub (i.comp_add_right π)).indicator measurableSet_Ioc

private theorem flip (x : ℝ) : E (x+π) = -E x := by
  rw [E,E,neg_add,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_neg π,
    neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one,mul_neg_one]

private theorem step_integral (i : Integrable f) (ab : a ≤ b-π) :
    (∫ x, oscillate (stepDiff f a b) x) = 2 * middle f a b := by
  let F := oscillate f
  have int : Integrable F := oscillate_integrable i
  have id : oscillate (stepDiff f a b) = (Ioc a (b-π)).indicator (fun x => F x + F (x+π)) := by
    ext1 x
    by_cases h : x ∈ Ioc a (b-π)
    · simp only [F,oscillate,stepDiff,indicator_of_mem h,flip,Complex.ofReal_sub]
      ring
    simp [oscillate,stepDiff,h]
  have ii (x y : ℝ) : IntervalIntegrable F volume x y := int.intervalIntegrable
  rw [id,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le ab,
    intervalIntegral.integral_add (ii _ _)
      (int.comp_add_right π).intervalIntegrable,intervalIntegral.integral_comp_add_right,
    sub_add_cancel]
  have first := intervalIntegral.integral_add_adjacent_intervals
    (ii a (a+π)) (ii (a+π) (b-π))
  have second := intervalIntegral.integral_add_adjacent_intervals
    (ii a (a+π)) (ii (a+π) b)
  unfold middle
  change _ = 2 * (((∫ x in a..b, F x) + ∫ x in a+π..b-π, F x)/2)
  rw [← first,← second]
  ring

theorem jump_integrable (i : Integrable g) : Integrable (jumpDiff g) :=
  i.sub (i.comp_sub_right π)

theorem jump_zero (i : Integrable g) : (∫ x, jumpDiff g x) = 0 := by
  unfold jumpDiff
  rw [integral_sub i (i.comp_sub_right π)]
  simp_rw [sub_eq_add_neg,integral_add_right_eq_self,add_neg_cancel]

theorem middle_identity (i : Integrable f) (ab : a ≤ b-π) :
    (∫ x, oscillate (jumpDiff (stepDiff f a b)) x) = 4 * middle f a b := by
  let g := stepDiff f a b
  have int := oscillate_integrable (step_integrable i a b)
  have eq : oscillate (jumpDiff g) = fun x => oscillate g x + oscillate g (x-π) := by
    ext1 x
    have e : E (x-π) = -E x := by
      have u := flip (x-π)
      rw [sub_add_cancel] at u
      rw [u,neg_neg]
    simp only [oscillate,jumpDiff,Complex.ofReal_sub,e]
    ring
  change (∫ x, oscillate (jumpDiff g) x) = _
  rw [eq,integral_add int (int.comp_sub_right π)]
  have tr : (∫ x, oscillate g (x-π)) = ∫ x, oscillate g x := by
    simp_rw [sub_eq_add_neg,integral_add_right_eq_self]
  rw [tr,step_integral i ab]
  ring

theorem middle_bound {B : ℝ → ℝ} (i : Integrable f) (ab : a ≤ b-π) (iB : Integrable B) (nn : ∀ x, 0 ≤ B x)
    (low : ∀ x, -B x ≤ jumpDiff (stepDiff f a b) x) :
    ‖middle f a b‖ ≤ (∫ x, B x) / 2 := by
  let g := stepDiff f a b
  have h := step_integrable i a b
  have j := jump_integrable h
  have z := norm_integral_le_integral_norm (oscillate (jumpDiff g)) (μ := volume)
  rw [middle_identity i ab,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num] at z
  have up : (∫ x, ‖oscillate (jumpDiff g) x‖) ≤ 2 * ∫ x, B x := by
    simp only [oscillate,norm_mul,norm_E,one_mul,Complex.norm_real,Real.norm_eq_abs]
    have w := integral_mono j.abs (j.add (iB.const_mul 2))
      (show (fun x => |jumpDiff g x|) ≤ fun x => jumpDiff g x + 2 * B x from fun x => by
        have l : -B x ≤ jumpDiff g x := low x
        change |jumpDiff g x| ≤ jumpDiff g x + 2 * B x
        rw [abs_le]
        constructor <;> linarith only [l,nn x])
    simp only [Pi.add_apply] at w
    rw [integral_add j (iB.const_mul 2),jump_zero h,zero_add,integral_const_mul] at w
    exact w
  linarith only [z,up]

end Matheron.Contact.Tangential
