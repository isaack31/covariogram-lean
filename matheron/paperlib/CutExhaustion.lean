import ImproperProfile
import RayLengths

/-! Any exhaustion which eventually contains each contact interval
has the same limit. In particular we may cut at a fixed tilted height
while varying the frequency. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory Real Matheron.Contact.Oscillation
open scoped ENNReal

open Jumps

namespace SupportedPhase
variable (p : SupportedPhase) {x y r s t k : ℝ} {n m : ℕ}

theorem exhaustion {l r : ℕ → ℝ} (pk : 0 < k) (t : ℝ)
    (hl : ∀ i, l i ∈ p.domain) (hr : ∀ i, r i ∈ p.domain)
    (fill : ∀ x ∈ p.domain, ∀ᶠ i in atTop, l i ≤ x ∧ x ≤ r i) :
    Tendsto (fun i => profileWave (Icc (l i) (r i)) p.φ k t) atTop (𝓝 (p.H k t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨x,hx,y,hy,_,h⟩ := p.improper pk t ε hε
  filter_upwards [fill _ hx,fill _ hy] with i hi hj
  exact h _ (hl i) _ (hr i) hi.1 hj.2

theorem sublevel_limit (cl : p.ClosedCuts) (pk : 0 < k) (t b : ℝ) :
    Tendsto (fun n => profileWave
      (Icc (p.atSlope t - p.reach t (-1) (grid n)) (p.atSlope t + p.reach t 1 (grid n)))
      p.φ k b) atTop (𝓝 (p.H k b)) := by
  have neg : |(-1:ℝ)| = 1 := by norm_num
  have l (n : ℕ) := p.reach_mem cl neg t (grid_nn n)
  have r (n : ℕ) := p.reach_mem cl abs_one t (grid_nn n)
  refine p.exhaustion pk b (fun n => ?_) (fun n => ?_) ?_
  · simpa only [neg_one_mul, sub_eq_add_neg] using (l n).2.1
  · simpa only [one_mul] using (r n).2.1
  intro x hx
  filter_upwards [grid_large.eventually (eventually_ge_atTop (p.centered t (x-p.atSlope t)))]
    with n hn
  have base : p.atSlope t + (x-p.atSlope t) ∈ p.domain := by simpa using hx
  rcases le_total x (p.atSlope t) with e|e
  · have a := sub_nonneg.mpr e
    have le : p.atSlope t-x ≤ p.reach t (-1) (grid n) := by
      apply (p.reach_iff cl neg t (grid_nn n) a).mpr
      exact ⟨a,by rwa [show (-1:ℝ)*(p.atSlope t-x) = x-p.atSlope t by ring],
        by rwa [show (-1:ℝ)*(p.atSlope t-x) = x-p.atSlope t by ring]⟩
    exact ⟨by linarith,by linarith [(r n).1]⟩
  · have a := sub_nonneg.mpr e
    have le : x-p.atSlope t ≤ p.reach t 1 (grid n) :=
      (p.reach_iff cl abs_one t (grid_nn n) a).mpr
        ⟨a,by rwa [one_mul],by rwa [one_mul]⟩
    exact ⟨by linarith [(l n).1], by linarith⟩

end SupportedPhase

end Matheron.Contact
