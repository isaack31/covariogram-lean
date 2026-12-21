import SupportedPhase
import BoundedOscillation

/-! The improper integral is the limit over contact intervals. Uniform
convergence on compact frequency intervals follows from the same
two tail bounds used for the Fourier windows. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory Real Matheron.Contact.Oscillation
open scoped ENNReal

namespace SupportedPhase
variable (p : SupportedPhase) {x y r s t k : ℝ} {n m : ℕ}

theorem wave_add {z : ℝ} (xy : x ≤ y) (yz : y ≤ z) (k t : ℝ) :
    profileWave (Icc x z) p.φ k t =
      profileWave (Icc x y) p.φ k t + profileWave (Icc y z) p.φ k t := by
  let ψ := fun u => k * (p.φ u - t*u)
  have f : Measurable ψ := measurable_const.mul (p.measurable.sub (measurable_const.mul measurable_id))
  have id (u : ℝ) : Complex.exp (↑(k*(t*u-p.φ u)) * Complex.I) = E (ψ u) := by
    rw [E, show -ψ u = k*(t*u-p.φ u) by unfold ψ; ring]
  unfold profileWave
  simp_rw [id, integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (xy.trans yz), ← intervalIntegral.integral_of_le xy,
    ← intervalIntegral.integral_of_le yz, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (Matheron.Contact.Oscillation.integrable f _ _)
      (Matheron.Contact.Oscillation.integrable f _ _)]

theorem outer_error {D : ℝ} (hx : x ∈ p.domain) (hy : y ∈ p.domain)
    (l : x ≤ p.atSlope (-(n:ℝ)^3)) (r : p.atSlope ((n:ℝ)^3) ≤ y)
    (d : 0 < D) (pk : 0 < k) (gap : |t| + D ≤ (n:ℝ)^3) :
    ‖profileWave (Icc x y) p.φ k t - profileWave (p.cut n) p.φ k t‖ ≤ 4 / D := by
  have ⟨hl,hr⟩ := p.tail_bounds hx hy l r d pk gap
  rw [cut, p.wave_add l ((p.ends n).trans r), p.wave_add (p.ends n) r,
    add_comm (profileWave (Icc (p.atSlope (-(n:ℝ)^3)) _) _ _ _), ← add_assoc, add_sub_cancel_right]
  exact (norm_add_le _ _).trans ((add_le_add hl hr).trans (le_of_eq (by ring)))

theorem truncation_error {D : ℝ} (nm : n ≤ m) (d : 0 < D) (pk : 0 < k)
    (gap : |t| + D ≤ (n:ℝ)^3) :
    ‖profileWave (p.cut m) p.φ k t - profileWave (p.cut n) p.φ k t‖ ≤ 4 / D := by
  have e : (n:ℝ)^3 ≤ (m:ℝ)^3 := by gcongr
  have l := p.mono (neg_le_neg e)
  have r := p.mono e
  exact p.outer_error (p.mem _) (p.mem _) l r d pk gap

def H (k t : ℝ) := limUnder atTop (fun n => profileWave (p.cut n) p.φ k t)

theorem eventually_large (r : ℝ) : ∀ᶠ n : ℕ in atTop, r ≤ (n:ℝ)^3 :=
  ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop r)

theorem converge (pk : 0 < k) (t : ℝ) :
    Tendsto (fun n => profileWave (p.cut n) p.φ k t) atTop (𝓝 (p.H k t)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨n,h⟩ := (eventually_large (|t| + 8/ε)).exists
  refine ⟨n,fun m hm => ?_⟩
  rw [dist_eq_norm]
  exact (p.truncation_error hm (by positivity) pk h).trans_lt
    (by rw [div_div_eq_mul_div]; linarith)

theorem error {D : ℝ} (d : 0 < D) (pk : 0 < k) (gap : |t| + D ≤ (n:ℝ)^3) :
    ‖p.H k t - profileWave (p.cut n) p.φ k t‖ ≤ 4 / D := by
  refine le_of_tendsto ((p.converge pk t).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact p.truncation_error hm d pk gap

theorem continuous (pk : 0 < k) : Continuous (p.H k) := by
  have uniform (R : ℝ) : TendstoUniformlyOn (fun n => profileWave (p.cut n) p.φ k)
      (p.H k) atTop (Icc (-R) R) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_large (R + 8/ε)] with n hn
    intro t ht
    rw [dist_eq_norm]
    have gap := (add_le_add (abs_le.mpr ht) le_rfl).trans hn
    exact (p.error (by positivity) pk gap).trans_lt (by rw [div_div_eq_mul_div]; linarith)
  apply continuous_iff_continuousAt.mpr
  intro t
  have c := (uniform (|t|+1)).continuousOn (Eventually.of_forall fun n =>
    (profile_analytic (p.compact n).measurableSet (p.compact n).isBounded
      p.measurable k).continuousOn.mono (subset_univ _)).frequently
  exact c.continuousAt (Icc_mem_nhds (by linarith [neg_le_abs t]) (by linarith [le_abs_self t]))

end SupportedPhase

end Matheron.Contact
