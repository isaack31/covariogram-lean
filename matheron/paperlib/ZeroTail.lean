import ZeroCounts

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

variable {m : ℂ → ℕ} {B : ℝ}

/-- Dyadic estimate without a partition of the infinite zero set. Restart
the induction at the least occupied radius of an arbitrary finite sample. -/
theorem Counts.tail (hc : Counts m B) (hb : 0 ≤ B) (s : Finset ℂ) (R : ℝ)
    (hr : 0 < R) (hs : ∀ a ∈ s, R ≤ ‖a‖) :
    ∑ a ∈ s, (m a : ℝ) / ‖a‖^2 ≤ 4 * B / R := by
  induction s using Finset.strongInductionOn generalizing R with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty]; positivity
    obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image s (fun a => ‖a‖) h
    have pos := hr.trans_le (hs z hz)
    let p : ℂ → Prop := fun a => ‖a‖ ≤ 2 * ‖z‖
    let : DecidablePred p := fun a => by unfold p; infer_instance
    have cut : s.filter (fun a => ¬ p a) ⊂ s :=
      Finset.filter_ssubset.mpr ⟨z,hz, not_not.mpr (by unfold p; linarith)⟩
    have out := ih _ cut (2 * ‖z‖) (by positivity)
      (fun a ha => (not_le.mp (Finset.mem_filter.mp ha).2).le)
    have inn := hc (2*‖z‖) (by positivity) (s.filter p)
      (fun a ha => (Finset.mem_filter.mp ha).2)
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    calc
      _ ≤ (∑ a ∈ s.filter p, (m a : ℝ)) / ‖z‖^2 + 4*B/(2*‖z‖) := by
        refine add_le_add ?_ out
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun a ha => ?_
        have l : ‖z‖ ≤ ‖a‖ := hmin a (Finset.mem_filter.mp ha).1
        gcongr
      _ ≤ B * (2 * ‖z‖) / ‖z‖^2 + 4*B/(2*‖z‖) := by gcongr
      _ = 4*B/‖z‖ := by field_simp; ring
      _ ≤ _ := by have l := hs z hz; gcongr

end Matheron.Liu
