import TailEnvelope

/-! A bound for the full middle interval, uniform in the total height W.
There is no differentiability requirement on the section density. -/
open Set MeasureTheory Real
noncomputable section
namespace Matheron.Contact.Tangential
namespace SixthRoot
variable {F : ℝ → ℝ} {C R q W : ℝ}

private theorem negative_part_of {f G : ℝ → ℝ} (hc : 0 ≤ C) (hR : π ≤ R) (hq : q < 1)
    (env : ∀ x, R ≤ depth W x → G x ≤ C*(depth W x)^q)
    (bounds : ∀ x, R ≤ depth W x →
      -(63*(π/depth W x)*G x) ≤ f x - f (x+π) ∧
      -(63*(π/depth W x)*G x) ≤ f x - f (x-π) ∧
      -(62*(π/depth W x)^2*G x) ≤ 2*f x - f (x+π) - f (x-π)) (x : ℝ) :
    -(edgeBound C R q x + edgeBound C R q (W-x)) ≤
      jumpDiff (stepDiff f R (W-R)) x := by
  have pos := pi_pos.trans_le hR
  apply (neg_le_neg (edge_depth hc pos q W x)).trans
  unfold jumpDiff stepDiff
  by_cases a : x ∈ Ioc R (W-R-π)
  · rw [indicator_of_mem a]
    have d : R ≤ depth W x := le_min a.1.le (by linarith [a.2,pi_pos])
    have b := bounds x d
    by_cases c : x-π ∈ Ioc R (W-R-π)
    · rw [indicator_of_mem c,sub_add_cancel]
      have w := edge_second hc pos d (env _ d)
      linarith only [w,b.2.2]
    rw [indicator_of_notMem c,sub_zero]
    have u : depth W x ≤ R+π := (min_le_left _ _).trans (by
      by_contra! e
      exact c ⟨by linarith, by linarith [a.2,pi_pos]⟩)
    exact (neg_le_neg (edge_first hc pos hq d u (env _ d))).trans b.1
  rw [indicator_of_notMem a]
  by_cases c : x-π ∈ Ioc R (W-R-π)
  · rw [indicator_of_mem c,sub_add_cancel,zero_sub,neg_sub]
    have d : R ≤ depth W x := le_min (by linarith [c.1,pi_pos]) (by linarith [c.2])
    have u : depth W x ≤ R+π := (min_le_right _ _).trans (by
      by_contra! e
      exact a ⟨by linarith [c.1,pi_pos], by linarith⟩)
    exact (neg_le_neg (edge_first hc pos hq d u (env _ d))).trans
      (bounds x d).2.1
  rw [indicator_of_notMem c,sub_zero]
  exact neg_nonpos.mpr (edge_nonneg hc pos _ _)

/-- The normalized error decays like R^(q-1) for every q < 1. -/
theorem middle_estimate_of {f G : ℝ → ℝ} (i : Integrable f)
    (hc : 0 ≤ C) (hR : π ≤ R) (wide : 2*R+2*π ≤ W) (hq : q < 1)
    (env : ∀ x, R ≤ depth W x → G x ≤ C*(depth W x)^q)
    (bounds : ∀ x, R ≤ depth W x →
      -(63*(π/depth W x)*G x) ≤ f x - f (x+π) ∧
      -(63*(π/depth W x)*G x) ≤ f x - f (x-π) ∧
      -(62*(π/depth W x)^2*G x) ≤ 2*f x - f (x+π) - f (x-π)) :
    ‖middle f R (W-R)‖ ≤ edgeCost q * C * R^(q-1) := by
  have pos := pi_pos.trans_le hR
  obtain ⟨ib,area⟩ := edge_integral C pos hq
  have int : Integrable (fun x => edgeBound C R q x + edgeBound C R q (W-x)) :=
    ib.add (ib.comp_sub_left W)
  refine (middle_bound i (by linarith [pi_pos]) int (fun x =>
    add_nonneg (edge_nonneg hc pos _ _) (edge_nonneg hc pos _ _))
    (negative_part_of hc hR hq env bounds)).trans ?_
  rw [integral_add ib (ib.comp_sub_left W),integral_sub_left_eq_self,area]
  exact le_of_eq (by ring)

theorem negative_part (h : SixthRoot F W) (hc : 0 ≤ C) (hR : π ≤ R) (hq : q < 1)
    (env : ∀ x, R ≤ depth W x → F x^6 ≤ C*(depth W x)^q) (x : ℝ) :
    -(edgeBound C R q x + edgeBound C R q (W-x)) ≤
      jumpDiff (stepDiff (fun s => F s^6) R (W-R)) x := by
  exact negative_part_of hc hR hq env (fun _ hx => h.neighbours (hR.trans hx)) x

theorem middle_estimate (h : SixthRoot F W) (i : Integrable (fun x => F x^6))
    (hc : 0 ≤ C) (hR : π ≤ R) (wide : 2*R+2*π ≤ W) (hq : q < 1)
    (env : ∀ x, R ≤ depth W x → F x^6 ≤ C*(depth W x)^q) :
    ‖middle (fun x => F x^6) R (W-R)‖ ≤ edgeCost q * C * R^(q-1) := by
  exact middle_estimate_of i hc hR wide hq env (fun _ hx => h.neighbours (hR.trans hx))

end SixthRoot
end Matheron.Contact.Tangential
