import TangentProfiles

open MeasureTheory Filter Metric
open scoped Topology
namespace Matheron.Contact

theorem chord_bounds {r l V K c C a b f g h L M : ℝ} (pr : 0 < r) (pl : 0 < l)
    (pv : 0 < V) (pk : 0 < K) (pc : 0 ≤ c) (pC : 0 ≤ C)
    (qlo : a*(r*l) ≤ h) (qhi : h ≤ b*(r*l)) (u : f ≤ l) (v : l/(K*V^8) ≤ g)
    (cap : L ≤ C*(f+h/r)) (low : c*min g ((h/V^9)/(r/V)) ≤ M) :
    L/l ≤ C*(1+b) ∧ c*min (1/K) a/V^8 ≤ M/l := by
  constructor
  · have hq : h/r ≤ b*l := (div_le_iff₀ pr).mpr (by linarith only [qhi])
    rw [div_le_iff₀ pl]
    exact cap.trans ((mul_le_mul_of_nonneg_left (add_le_add u hq) pC).trans_eq (by ring))
  · have hq : a*(l/V^8) ≤ (h/V^9)/(r/V) := by
      rw [show h/V^9/(r/V) = (h/r)/V^8 by field_simp]
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (le_div_iff₀ pr).mpr (by linarith only [qlo])
    rw [le_div_iff₀ pl,show c*min (1/K) a/V^8*l = c*(min (1/K) a*(l/V^8)) by ring]
    refine le_trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) pc) low
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ l/V^8)).trans ?_
      rw [show 1/K*(l/V^8) = l/(K*V^8) by field_simp]
      exact v
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hq

/-- Zero-intercept profiles. Only two evaluations of the limiting chord
are needed for this test. The depth need only be comparable to r times l. -/
theorem chord_test {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (y : ℕ → X) (r l h : ℕ → ℝ) (L : ℕ → ℝ → ℝ)
    {κ : Measure ℝ} {z : ℂ} {V K c C a b : ℝ}
    (hv : 2 ≤ V) (pk : 0 < K) (pc : 0 ≤ c) (pC : 0 ≤ C)
    (gap : C*(1+b) < V*(c*min (1/K) a))
    (bounds : ∀ᶠ n in atTop, 0 < r n ∧ 0 < l n ∧
      a*(r n*l n) ≤ h n ∧ h n ≤ b*(r n*l n) ∧
      μ.real (ball (y n) (r n)) ≤ l n ∧ l n/(K*V^8) ≤ μ.real (ball (y n) (r n/V)) ∧
      L n (h n) ≤ C*(μ.real (ball (y n) (r n))+h n/r n) ∧
      c*min (μ.real (ball (y n) (r n/V))) ((h n/V^9)/(r n/V)) ≤ L n (h n/V^9))
    (top : Tendsto (fun n => L n (h n)/l n) atTop (𝓝 (∫ s : ℝ, min 1 s ∂κ)))
    (bot : Tendsto (fun n => L n (h n/V^9)/l n) atTop (𝓝 (∫ s : ℝ, min (1/V^9) s ∂κ)))
    (hz : z ≠ 0) (hr : 0 ≤ z.re) (unit : ‖z‖ ≤ 1) (support : ∀ᵐ s ∂κ, 0 ≤ s) :
    (∫ s : ℝ, 1 - Complex.exp (-(s : ℂ) * z) ∂κ) ≠ 0 := by
  have pair := bounds.mono fun n ⟨pr,pl,qlo,qhi,u,v,upper,lower⟩ =>
    chord_bounds pr pl (by linarith : 0 < V) pk pc pC qlo qhi u v upper lower
  exact reduced_cap hv gap hz hr unit support (le_of_tendsto top (pair.mono fun _ h => h.1))
    (ge_of_tendsto bot (pair.mono fun _ h => h.2))

end Matheron.Contact
