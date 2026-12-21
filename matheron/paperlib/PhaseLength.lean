import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! The norm here can be any support norm. The scale b is π in
the application. Bounding the variation of log r along an arbitrary
finite chain also bounds every prefix of an infinite chain. -/
open Finset
namespace Matheron.DoubleTilt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem ratio_step {r s b : ℝ} {u v : E} (hr : 0 < r) (hs : 0 < s)
    (hu : ‖u‖ = 1) (gap : r - s ≤ b) (sep : 2*b ≤ ‖r • u - s • v‖)
    (rev : s - r ≤ b) : Real.log r - Real.log s ≤ ‖u-v‖ := by
  have est : ‖r • u - s • v‖ ≤ b + s * ‖u-v‖ := by
    have eq : r • u - s • v = (r - s) • u + s • (u-v) := by
      rw [sub_smul,smul_sub]; abel
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,hu,mul_one,Real.norm_eq_abs,Real.norm_of_nonneg hs.le]
    exact add_le_add_left (abs_le.mpr ⟨by linarith,gap⟩) _
  rw [← Real.log_div hr.ne' hs.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hr hs)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hs]
  linarith

theorem phase_step {r s b : ℝ} {u v : E} (hr : 0 < r) (hs : 0 < s)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (gap : |r-s| ≤ b)
    (sep : 2*b ≤ ‖r • u - s • v‖) : |Real.log r - Real.log s| ≤ ‖u-v‖ := by
  obtain ⟨lo,hi⟩ := abs_le.mp gap
  have rev : s - r ≤ b := by linarith
  refine abs_le.mpr ⟨?_,ratio_step hr hs hu hi sep rev⟩
  rw [norm_sub_rev] at sep
  rw [norm_sub_rev u v]
  linarith [ratio_step hs hr hv rev sep hi]

theorem phase_chain (r : ℕ → ℝ) (u : ℕ → E) {b : ℝ} (n : ℕ)
    (pos : ∀ i ≤ n, 0 < r i) (unit : ∀ i ≤ n, ‖u i‖ = 1)
    (gap : ∀ i < n, |r (i+1)-r i| ≤ b)
    (sep : ∀ i < n, 2*b ≤ ‖r (i+1) • u (i+1) - r i • u i‖) :
    |Real.log (r n) - Real.log (r 0)| ≤ ∑ i ∈ range n, ‖u (i+1)-u i‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := phase_step (pos _ le_rfl) (pos n (by omega)) (unit _ le_rfl)
      (unit n (by omega)) (gap n (by omega)) (sep n (by omega))
    have prev := ih (fun i hi => pos i (by omega)) (fun i hi => unit i (by omega))
      (fun i hi => gap i (by omega)) (fun i hi => sep i (by omega))
    rw [sum_range_succ,← sub_add_sub_cancel (Real.log (r (n+1))) (Real.log (r n))
      (Real.log (r 0)),add_comm (∑ i ∈ range n, _)]
    exact (abs_add_le _ _).trans (add_le_add step prev)

end Matheron.DoubleTilt
