import ImproperWave
import WindowOscillation

/-! The contact slopes ±n³ give a common sequence of frequency
windows for the two scales. No subsequence extraction is needed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory Real Matheron.Contact.Oscillation
open scoped ENNReal

namespace SupportedPhase
variable (p : SupportedPhase) {x y r s t k : ℝ} {n m : ℕ}

def radius (n : ℕ) := ((n:ℝ)^3 + (n:ℝ)^2) / (2*π)
def err (n : ℕ) := 4 / (n:ℝ)^2

theorem small_error : Tendsto (fun n => err n ^ 2 * radius n) atTop (𝓝 0) := by
  have z : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have h := (z.add (z.pow 2)).const_mul (8/π)
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold err radius
  field_simp
  ring

theorem estimates {a : ℝ} (pa : 0 < a) (hn : 0 < n) :
    Window.Estimates (p.cut n) (p.cut (n+1)) p.φ a (radius n) (err n) (p.H 1) (p.H a) := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have c : 0 < 2 * π := by positivity
  have r : 0 < radius n := by unfold radius; positivity
  have id : radius n * (2*π) = (n:ℝ)^3 + (n:ℝ)^2 := div_mul_cancel₀ _ c.ne'
  have arg (ξ : ℝ) : |-2*π*ξ| = |ξ| * (2*π) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0:ℝ)<2),
      mul_comm]
  have tails (b : ℝ) (pb : 0 < b) (ξ : ℝ) (h : |ξ| ≤ radius n) :
      ‖p.H b (-2*π*ξ) - Window.H (p.cut (n+1)) p.φ b ξ‖ ≤ err n := by
    apply p.error (pow_pos pn 2) pb
    rw [arg]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h c.le, id, sq_nonneg (n:ℝ),pn]
  refine ⟨r,tails 1 zero_lt_one,tails a pa,?_⟩
  intro ξ h
  let D := |ξ| * (2*π) - (n:ℝ)^3
  have gap := mul_lt_mul_of_pos_right h c
  have pos : 0 < D := by unfold D; linarith [sq_nonneg (n:ℝ)]
  have out := p.interior_bound (t := -2*π*ξ) n pos zero_lt_one (by rw [arg]; unfold D; linarith)
  refine (mul_le_mul_of_nonneg_left out (abs_nonneg ξ)).trans ?_
  have cross : |ξ| * (n:ℝ)^2 ≤ radius n * D := by
    unfold D
    linarith only [congrArg (· * |ξ|) id, mul_le_mul_of_nonneg_right h.le (pow_pos pn 3).le]
  unfold err
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ pos (pow_pos pn 2)]
  linarith only [cross,mul_pos r pos]

def windows {a : ℝ} (pa : 0 < a)
    (live : ∃ n, 0 < volume.real (p.cut n))
    (growth : ∃ (C : ℝ) (k : ℕ), ∀ᶠ n in atTop, volume.real (p.cut n) ≤ C * (n:ℝ)^k) :
    WindowData (p.H 1) (p.H a) a where
  φ := p.φ
  J := p.cut
  R := radius
  e := err
  measurable := p.measurable
  sets := fun n => (p.compact n).measurableSet
  finite := fun n => (p.compact n).measure_lt_top.ne
  nested := p.nested
  live := live
  growth := growth
  small := small_error
  estimates := (eventually_gt_atTop 0).mono fun _ hn => p.estimates pa hn

end SupportedPhase

end Matheron.Contact
