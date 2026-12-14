import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

/-- The integral of an increment of a nondecreasing function is
controlled by two end intervals, regardless of their overlap. -/
private theorem increment_bound {V : ℝ → ℝ} (mono : Monotone V)
    {a b h T : ℝ} (pos : 0 ≤ h) (lo : ∀ t, 0 ≤ V t) (hi : ∀ t, V t ≤ T) :
    (∫ t in a..b, V (t+h) - V t) ≤ h*T := by
  have int (u v) : IntervalIntegrable V volume u v := mono.intervalIntegrable
  have shift : Monotone (fun t => V (t+h)) := fun _ _ e => mono (add_le_add_left e h)
  rw [intervalIntegral.integral_sub shift.intervalIntegrable (int a b),
    intervalIntegral.integral_comp_add_right]
  have step (x : ℝ) : x ≤ x+h := le_add_of_nonneg_right pos
  have left : 0 ≤ ∫ t in a..a+h, V t :=
    intervalIntegral.integral_nonneg (step a) (fun t _ => lo t)
  have right : (∫ t in b..b+h, V t) ≤ h*T := by
    have e := intervalIntegral.integral_mono_on (μ := volume) (step b)
      (int b (b+h)) (intervalIntegrable_const (c := T)) (fun t _ => hi t)
    simpa [intervalIntegral.integral_const,smul_eq_mul] using e
  linarith only [left,right,intervalIntegral.integral_add_adjacent_intervals
    (int a (a+h)) (int (a+h) (b+h)),intervalIntegral.integral_add_adjacent_intervals
    (int a b) (int b (b+h))]

/-- An integrable quantity controlled by translates of a metric-valued
BV function. No differentiability or absolute continuity of G is needed. -/
theorem integral_le_bv_shift {E : Type*} [PseudoMetricSpace E] {G : ℝ → E}
    (bv : BoundedVariationOn G univ) {a b h w : ℝ} (ab : a ≤ b) (pos : 0 ≤ h)
    (hw : 0 ≤ w) {g : ℝ → ℝ} (ig : Integrable g)
    (outside : ∀ t ∉ Ioc a b, g t = 0)
    (bound : ∀ t, |g t| ≤ w * dist (G t) (G (t+h))) :
    |∫ t, g t| ≤ w * (h * (eVariationOn G univ).toReal) := by
  let V (t : ℝ) := (eVariationOn G (Icc a t)).toReal
  have fin (s : Set ℝ) : eVariationOn G s ≠ ∞ := bv.mono (subset_univ s)
  have mono : Monotone V := fun x y e =>
    ENNReal.toReal_mono (fin _) (eVariationOn.mono G (Icc_subset_Icc_right e))
  have hi (t : ℝ) : V t ≤ (eVariationOn G univ).toReal :=
    ENNReal.toReal_mono (fin _) (eVariationOn.mono G (subset_univ _))
  have dom (t) (ht : t ∈ Icc a b) : |g t| ≤ w * (V (t+h)-V t) := by
    apply (bound t).trans
    apply mul_le_mul_of_nonneg_left _ hw
    have le : t ≤ t+h := le_add_of_nonneg_right pos
    have eq := eVariationOn.Icc_add_Icc G ht.1 le (mem_univ t)
    simp only [univ_inter] at eq
    have d := ENNReal.toReal_mono (fin (Icc t (t+h)))
      (eVariationOn.edist_le G (left_mem_Icc.mpr le) (right_mem_Icc.mpr le))
    rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at d
    unfold V
    rw [← eq,ENNReal.toReal_add (fin _) (fin _),add_sub_cancel_left]
    exact d
  have reduc : (∫ t, g t) = ∫ t in a..b, g t := by
    rw [intervalIntegral.integral_of_le ab,← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun t => by
      by_cases ht : t ∈ Ioc a b
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht,outside t ht]))
  rw [reduc]
  have shift : Monotone (fun t => V (t+h)) := fun _ _ e => mono (add_le_add_left e h)
  have ints : IntervalIntegrable (fun t => V (t+h)-V t) volume a b :=
    shift.intervalIntegrable.sub mono.intervalIntegrable
  calc
    _ ≤ ∫ t in a..b, |g t| := by
      rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
      exact abs_integral_le_integral_abs
    _ ≤ ∫ t in a..b, w*(V (t+h)-V t) :=
      intervalIntegral.integral_mono_on ab ig.abs.intervalIntegrable (ints.const_mul w) dom
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (increment_bound mono pos (fun _ => ENNReal.toReal_nonneg) hi) hw

end Matheron.Fibre.Modes.Horizontal
