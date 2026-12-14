import CommonClusters

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- One chart only. Its domain in the parameter and its radial range
need not be shared by charts chosen at other points. -/
def ChartAt (m : W → ℂ → ℕ) (x : W) (R : ℝ) : Prop :=
  ∃ (l : ℕ) (n : Fin l → ℕ) (C : ∀ i, Cluster x (n i)),
    ∀ᶠ y in 𝓝 x, ∀ φ : ℂ → ℝ, (∀ a, R < ‖a‖ → φ a = 0) →
      ∑' a : ℂ, (m y a : ℝ) * φ a = ∑ i, ∑ j, φ ((C i).root y j)

def discCount (m : ℂ → ℕ) (a : ℂ) (r : ℝ) :=
  ∑' z : ℂ, (m z : ℝ) * (if dist z a < r then 1 else 0)

theorem discCount_congr {m n : ℂ → ℕ} {a : ℂ} {r R : ℝ} (p : r < R - ‖a‖)
    (e : ∀ z, ‖z‖ ≤ R → m z = n z) : discCount m a r = discCount n a r := by
  apply tsum_congr
  intro z
  split
  · rw [e z (by linarith [dist_triangle z a 0, dist_zero_right z, dist_zero_right a])]
  · simp

/-- A small circle around any fixed point recovers its multiplicity
throughout a neighbourhood, even when a multiple root splits. -/
theorem ChartAt.count {m : W → ℂ → ℕ} {x : W} {R : ℝ} (h : ChartAt m x R)
    {a : ℂ} (ha : ‖a‖ < R) : ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ᶠ y in 𝓝 x, discCount (m y) a r = (m x a : ℝ) := by
  classical
  obtain ⟨l,n,C,eq⟩ := h
  have far : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, (C i).center ≠ a → r < dist (C i).center a := by
    refine eventually_all.mpr fun i => ?_
    by_cases q : (C i).center = a
    · exact Eventually.of_forall fun _ e => False.elim (e q)
    exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT (dist_pos.mpr q))).mono
      fun _ h _ => h.2
  filter_upwards [far, Ioo_mem_nhdsGT (sub_pos.mpr ha)] with r hr hR
  let φ : ℂ → ℝ := fun z => if dist z a < r then 1 else 0
  have bd : ∀ z : ℂ, R < ‖z‖ → φ z = 0 := by
    intro z hz
    exact ite_eq_right (by linarith [hR.2, dist_triangle z a 0, dist_zero_right z, dist_zero_right a])
  have lab : ∀ᶠ y in 𝓝 x, ∀ i, ∀ j, φ ((C i).root y j) =
      (if (C i).center = a then 1 else 0) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have d := ((C i).cont j).dist (continuousAt_const (y := a))
    by_cases q : (C i).center = a
    · have l : dist ((C i).root x j) a < r := by rw [(C i).same, q, dist_self]; exact hR.1
      exact (d.eventually (gt_mem_nhds l)).mono fun _ e => (ite_eq_left e).trans (ite_eq_left q).symm
    · have l : r < dist ((C i).root x j) a := by rw [(C i).same]; exact hr i q
      exact (d.eventually (lt_mem_nhds l)).mono fun _ e =>
        (ite_eq_right (not_lt.mpr (le_of_lt e))).trans (ite_eq_right q).symm
  let δ : ℂ → ℝ := fun z => if z = a then 1 else 0
  have dp : ∀ z : ℂ, R < ‖z‖ → δ z = 0 := by
    intro z hz
    exact ite_eq_right (fun e => by rw [e] at hz; linarith)
  have center := eq.self_of_nhds δ dp
  simp only [δ, mul_ite, mul_one, mul_zero, tsum_ite_eq, (C _).same] at center
  filter_upwards [eq,lab] with y ey ly
  exact (ey φ bd).trans ((Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ly i j).trans center.symm)

end Matheron.Liu
