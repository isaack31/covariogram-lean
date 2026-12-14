import LogEnvelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

open Filter Set Metric MeasureTheory Real
open scoped Topology
noncomputable section
namespace Matheron.Liu

local notation "S" => sphere (0 : ℂ) 1

/-- Only the two points on the imaginary axis need to be discarded. -/
theorem circle_vanish {p : ℕ → ℂ → ℝ} (hc : ∀ n, Continuous (p n))
    {M : ℝ} (hb : ∀ n, ∀ z ∈ S, ‖p n z‖ ≤ M)
    (ht : ∀ z ∈ S, z.re ≠ 0 → Tendsto (fun n => p n z) atTop (𝓝 0)) :
    Tendsto (fun n => circleAverage (p n) 0 1) atTop (𝓝 0) := by
  let μ := volume.restrict (Ioc 0 (2*π))
  let w := circleMap 0 1
  have hw (θ : ℝ) : w θ ∈ S := circleMap_mem_sphere _ zero_le_one _
  have avoid : ∀ᵐ θ ∂μ, (w θ).re ≠ 0 := by
    let bad := range fun k : ℤ => (2 * (k:ℝ) + 1) * π / 2
    have ne : ∀ᵐ θ ∂volume, θ ∉ bad := by
      have null : volume bad = 0 := (countable_range _).measure_zero _
      exact ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using null)
    apply ae_restrict_of_ae
    filter_upwards [ne] with θ hθ
    rw [show (w θ).re = Real.cos θ by simp only [w,circleMap_zero_re,one_mul]]
    intro h
    obtain ⟨k,e⟩ := Real.cos_eq_zero_iff.mp h
    exact hθ ⟨k,e.symm⟩
  have hi : Integrable (fun _ : ℝ => M) μ := by
    unfold μ
    exact integrable_const _
  have t := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n θ => p n (w θ)) (f := fun _ => (0:ℝ)) (fun _ => M)
    (fun n => ((hc n).comp (continuous_circleMap 0 1)).aestronglyMeasurable) hi
    (fun n => Eventually.of_forall fun θ => hb n _ (hw θ))
    (avoid.mono fun θ hθ => ht _ (hw θ) hθ)
  rw [integral_zero] at t
  simp only [circleAverage,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simpa only [mul_zero] using t.const_mul (2 * π)⁻¹

/-- A reverse Fatou estimate with a continuous majorant of the limiting
values. The positive excess is uniformly bounded and tends to zero. -/
theorem circle_upper {p : ℕ → ℂ → ℝ} {a M : ℝ} {q : ℂ → ℝ}
    (hc : ∀ n, Continuous (p n)) (hq : Continuous q)
    (hb : ∀ n, ∀ z ∈ S, p n z ≤ M)
    (low : ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 a) ∧ ∀ n, r n ≤ circleAverage (p n) 0 1)
    (top : ∀ z ∈ S, z.re ≠ 0 → ∃ (r : ℕ → ℝ) (d : ℝ), Tendsto r atTop (𝓝 d) ∧
      d ≤ q z ∧ ∀ n, p n z ≤ r n) :
    a ≤ circleAverage q 0 1 := by
  obtain ⟨r,hr,le⟩ := low
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hq.continuousOn
  let e (n : ℕ) (z : ℂ) := max (p n z - q z) 0
  have ce (n : ℕ) : Continuous (e n) := ((hc n).sub hq).max continuous_const
  have t : Tendsto (fun n => circleAverage (e n) 0 1) atTop (𝓝 0) := by
    apply circle_vanish ce (M := max (M+C) 0)
    · intro n z hz
      rw [Real.norm_of_nonneg (show 0 ≤ e n z from le_max_right _ _)]
      have b := hC z hz
      rw [Real.norm_eq_abs,abs_le] at b
      exact max_le_max (by linarith only [hb n z hz,b.1]) le_rfl
    · intro z hz nz
      obtain ⟨s,d,hs,hd,up⟩ := top z hz nz
      have u := (hs.sub_const (q z)).max (tendsto_const_nhds (x := (0:ℝ)))
      rw [max_eq_right (sub_nonpos.mpr hd)] at u
      exact tendsto_const_nhds.squeeze u (fun _ => le_max_right _ _)
        (fun n => max_le_max (sub_le_sub (up n) le_rfl) le_rfl)
  have he := t.const_add (circleAverage q 0 1)
  rw [add_zero] at he
  refine le_of_tendsto_of_tendsto hr he (Eventually.of_forall fun n => (le n).trans ?_)
  dsimp only
  rw [← circleAverage_add hq.continuousOn.circleIntegrable'
    (ce n).continuousOn.circleIntegrable']
  apply circleAverage_mono (hc n).continuousOn.circleIntegrable'
    (hq.add (ce n)).continuousOn.circleIntegrable'
  intro z _
  exact sub_le_iff_le_add'.mp (le_max_left (p n z - q z) 0)

end Matheron.Liu
