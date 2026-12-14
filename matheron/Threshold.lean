import Sharpness
import Reduction

open MeasureTheory Set Metric
noncomputable section
namespace Matheron.Products

attribute [local instance] pairMeas pairBorel

/-- All diameter-to-inradius ratios of ambiguous bodies in the Euclidean
space of dimension d+4. Membership refers to the true volume covariogram. -/
def ratios (d : ℕ) : Set ℝ :=
  {x | ∃ K : Set (Model d), Ambiguous K ∧ x = diam K / inradius K}

/-- Unconditional upper obstruction. Every open interval immediately above
2√2 contains a genuine ambiguous ratio. No bridge or external lemma is assumed. -/
theorem arbitrarily_close (d : ℕ) {b : ℝ} (hb : 2 * Real.sqrt 2 < b) :
    ∃ x ∈ ratios d, 2 * Real.sqrt 2 < x ∧ x < b := by
  let c := (Real.sqrt 2 + b / 2) / 2
  have hc : Real.sqrt 2 < c := by dsimp [c]; linarith
  have hc' : 2 * c < b := by dsimp [c]; linarith
  obtain ⟨K, ha, _, _, hd, hr⟩ := sharpness d hc
  have hp := ha.1.inball.1
  have sq : 0 < Real.sqrt 2 := by positivity
  have e : Real.sqrt 2 * (c / Real.sqrt 2) = c := mul_div_cancel₀ _ sq.ne'
  have large : 1 < c / Real.sqrt 2 := (one_lt_div sq).mpr hc
  refine ⟨_, ⟨K, ha, rfl⟩, (lt_div_iff₀ hp).mpr ?_, (div_lt_iff₀ hp).mpr ?_⟩
  · rw [hd, hr]
    linarith only [e, hc]
  · have bp : 0 < b := by linarith
    have r : 1 < inradius K := by rw [hr]; linarith
    rw [hd]
    exact hc'.trans (lt_mul_of_one_lt_right bp r)

/-- The product examples supply the upper bound. Any strict lower
bound at the same threshold proves both sharpness and non-attainment. -/
theorem sharp_infimum_of_lower (d : ℕ) (strict : ∀ x ∈ ratios d, 2 * Real.sqrt 2 < x) :
    IsGLB (ratios d) (2 * Real.sqrt 2) ∧ 2 * Real.sqrt 2 ∉ ratios d := by
  refine ⟨⟨fun x hx => (strict x hx).le, ?_⟩, fun hx => (lt_irrefl _ (strict _ hx))⟩
  intro b low
  by_contra! h
  obtain ⟨x, hx, _, xb⟩ := arbitrarily_close d h
  exact xb.not_ge (low hx)

theorem sharp_infimum_of_bridge (d : ℕ)
    (bridge : ∀ {K L : Set (Model d)} (hK : Body K) (hL : Body L), AnalyticBridge hK hL) :
    IsGLB (ratios d) (2 * Real.sqrt 2) ∧ 2 * Real.sqrt 2 ∉ ratios d := by
  apply sharp_infimum_of_lower
  rintro x ⟨K, ⟨hK, L, hL, eq, bad⟩, rfl⟩
  exact (lt_div_iff₀ hK.inball.1).mpr
    (diameter_of_bridge hK hL (bridge hK hL) eq bad)

end Matheron.Products
