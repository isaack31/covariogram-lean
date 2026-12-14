import CutError
import ZeroTail

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Complex

def traceCut (m : ℂ → ℕ) (k : ℕ) (b : ℂ) (T : ℝ) :=
  ∑' a : ℂ, (m a : ℝ) * cutoff b (level k T) (weight k a)

variable {m : ℂ → ℕ} {k : ℕ} {B T : ℝ} {b : ℂ}

theorem finite_cut_error (hc : Counts m B) (h0 : m 0 = 0) (hp : 0 ≤ B)
    (ht : 1 ≤ T) (hk : 2 ≤ k) (hb : ‖b‖ = 1) (s : Finset ℂ) :
    ∑ a ∈ s, |((m a : ℝ) * (b * weight k a).re) -
      (m a : ℝ) * cutoff b (level k T) (weight k a)| ≤ B * (loss k B + 4) / T := by
  have t : 0 < T := by linarith
  let p := fun a : ℂ => ‖a‖ ≤ T^2
  let : DecidablePred p := fun a => by unfold p; infer_instance
  have inn := hc (T^2) (by positivity) (s.filter p) (fun _ h => (Finset.mem_filter.mp h).2)
  have out := hc.tail hp (s.filter (fun a => ¬ p a)) (T^2) (by positivity)
    (fun _ h => (not_le.mp (Finset.mem_filter.mp h).2).le)
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  calc
    _ ≤ (∑ a ∈ s.filter p, (m a : ℝ)) * (loss k B / T^3) +
          ∑ a ∈ s with ¬p a, (m a : ℝ) / ‖a‖^2 := by
      rw [Finset.sum_mul]
      apply add_le_add
      · refine Finset.sum_le_sum fun a ha => ?_
        by_cases e : m a = 0
        · simp [e]
        have ne : a ≠ 0 := by rintro rfl; contradiction
        rw [← mul_sub, abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (weight_inner hk ht (Finset.mem_filter.mp ha).2
          ne (hc.lower a e ne) hb) (by positivity)
      · refine Finset.sum_le_sum fun a ha => ?_
        rw [← mul_sub, abs_mul, Nat.abs_cast, div_eq_mul_one_div (m a : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (weight_tail hk ht (not_le.mp (Finset.mem_filter.mp ha).2) hb).2 (by positivity)
    _ ≤ B*T^2 * (loss k B / T^3) + 4*B/T := by
      have pos : 0 ≤ loss k B := by unfold loss; positivity
      refine add_le_add (mul_le_mul_of_nonneg_right inn (by positivity))
        (out.trans (by have a : T ≤ T^2 := by nlinarith
                       gcongr))
    _ = _ := by field_simp

theorem traceCut_estimate (hc : Counts m B) (h0 : m 0 = 0) (hp : 0 ≤ B)
    (ht : 1 ≤ T) (hk : 2 ≤ k) (hb : ‖b‖ = 1)
    (hs : Summable (fun a => (m a : ℂ) * weight k a)) :
    dist (b * powerMoment m k).re (traceCut m k b T) ≤ B * (loss k B + 4) / T := by
  let f := fun a => (m a : ℝ) * (b * weight k a).re
  let g := fun a => (m a : ℝ) * cutoff b (level k T) (weight k a)
  have F : HasSum f (b * powerMoment m k).re := by
    convert Complex.hasSum_re (hs.hasSum.mul_left b) using 1
    funext a
    dsimp [f]
    rw [mul_left_comm b, ← Complex.ofReal_natCast, re_ofReal_mul]
    rfl
  have bd : ∀ s : Finset ℂ, ∑ a ∈ s, |f a - g a| ≤ B * (loss k B + 4) / T :=
    finite_cut_error hc h0 hp ht hk hb
  have d : Summable (fun a => |f a - g a|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) bd
  have G : Summable g := by
    have h := F.summable.sub d.of_abs
    simpa [sub_sub_cancel] using h
  rw [Real.dist_eq, ← F.tsum_eq]
  change |∑' a, f a - ∑' a, g a| ≤ _
  rw [← F.summable.tsum_sub G]
  rw [← Real.norm_eq_abs]
  have dn : Summable (fun a => ‖f a - g a‖) := by simpa [Real.norm_eq_abs] using d
  exact (norm_tsum_le_tsum_norm dn).trans (by simpa [Real.norm_eq_abs] using d.tsum_le_of_sum_le bd)

end Matheron.Liu
