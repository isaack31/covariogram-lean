import JumpKernel
import Mathlib.Analysis.Normed.Group.Tannery

/-! A positive sum of jumps sampled at two frequencies on a geometric orbit. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

variable {ι : Type*} {a : ℝ}

def wave (w u : ι → ℝ) (t : ℝ) : ℂ :=
  ∑' i, (w i : ℂ) * kernel (t * u i)

/-- The weights may depend on the displacement. No moment of the
locations is assumed. The majorant and drift are relative to the masses. -/
structure Orbit (ι : Type*) (a : ℝ) where
  x : ℕ → ℝ
  u : ι → ℝ
  μ : ι → ℝ
  w : ℕ → ι → ℝ
  M : ℝ
  pos : 0 < a
  small : a < 1
  ne : ∀ n, x n ≠ 0
  step : ∀ n, x (n+1) = a * x n
  zero : Tendsto x atTop (𝓝 0)
  mass : Summable μ
  nonneg : ∀ i, 0 ≤ μ i
  atom : ∃ i, 0 < μ i ∧ u i ≠ 0
  weight : ∀ n i, 0 ≤ w n i
  bound : ∀ n i, w n i ≤ 4 * μ i
  limit : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (μ i))
  slope : 0 ≤ M
  drift : ∀ n i, |w n i - w (n+1) i| ≤ M * |x n| * w (n+1) i

namespace Orbit
variable (o : Orbit ι a)

def G (n : ℕ) : ℝ := ‖wave (o.w n) o.u (o.x n)‖

theorem weights (n : ℕ) : Summable (o.w n) :=
  Summable.of_nonneg_of_le (o.weight n) (o.bound n) (o.mass.mul_left 4)

theorem terms (n : ℕ) (t : ℝ) :
    Summable fun i => (o.w n i : ℂ) * kernel (t * o.u i) := by
  apply Summable.of_norm_bounded ((o.weights n).mul_right 2)
  intro i
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (o.weight n i)]
  exact mul_le_mul_of_nonneg_left (norm_kernel _) (o.weight n i)

theorem decay : Tendsto o.G atTop (𝓝 0) := by
  have h : Tendsto (fun n => wave (o.w n) o.u (o.x n)) atTop (𝓝 (∑' _ : ι, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun n i => (o.w n i : ℂ) * kernel (o.x n * o.u i)) ((o.mass.mul_left 4).mul_right 2) ?_ ?_
    · intro i
      have c : Continuous (fun t => (t : ℝ) * o.u i) := by fun_prop
      have k : Continuous kernel := by unfold kernel; fun_prop
      simpa using (o.limit i).ofReal.mul
        (((k.comp c).tendsto _).comp o.zero)
    · exact Eventually.of_forall fun n i => by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (o.weight n i)]
        exact mul_le_mul (o.bound n i) (norm_kernel _) (norm_nonneg _)
          ((o.weight n i).trans (o.bound n i))
  unfold G
  simpa only [tsum_zero, norm_zero] using h.norm

end Orbit

end Matheron.Contact.Jumps
