import PeriodChord
import Mathlib.MeasureTheory.Integral.Prod

/-! Sliding a half-period through a finite sublevel interval gives
a Fubini formula for its sine integral. Endpoints of flat parts are
handled by half-open intervals. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

open MeasureTheory Set Real
namespace Period

private theorem cosine_slice {y : ℝ} (hy : y ∈ Icc 0 (2*π)) :
    (∫ t in Ico (0:ℝ) π, (Ico (y-π) y).indicator cos t) = sin y := by
  rw [setIntegral_indicator measurableSet_Ico, Ico_inter_Ico, integral_Ico_eq_integral_Ioc]
  rcases le_total y π with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), min_eq_right h,
      ← intervalIntegral.integral_of_le hy.1, integral_cos, sin_zero, sub_zero]
  · rw [max_eq_right (sub_nonneg.mpr h), min_eq_left h,
      ← intervalIntegral.integral_of_le (by linarith [hy.2] : y-π ≤ π), integral_cos,
      sin_pi, sin_sub_pi]
    ring

theorem slices {D ψ : ℝ → ℝ} (hc : Continuous D) (hm : Monotone D)
    (inv : ∀ u ∈ Ioc (D 0) (D (2*π)), ∀ t ∈ Icc 0 (2*π), ψ u ≤ t ↔ u ≤ D t) :
    (∫ u in Ioc (D 0) (D (2*π)), sin (ψ u)) = test D := by
  let μ := (volume : Measure ℝ).restrict (Ioc (D 0) (D (2*π)))
  let ν := (volume : Measure ℝ).restrict (Ico 0 π)
  let F (u t : ℝ) := (Ioc (D t) (D (t+π))).indicator (fun _ => cos t) u
  have int : Integrable (Function.uncurry F) (μ.prod ν) := by
    have ms : MeasurableSet {p : ℝ × ℝ | D p.2 < p.1 ∧ p.1 ≤ D (p.2+π)} :=
      (measurableSet_lt (hc.measurable.comp measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst
          (hc.measurable.comp (measurable_snd.add measurable_const)))
    have c : Integrable cos ν := continuous_cos.integrableOn_Icc.mono_set Ico_subset_Icc_self
    exact (c.comp_snd μ).indicator ms
  have left : (fun u => ∫ t, F u t ∂ν) =ᵐ[μ] fun u => sin (ψ u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have p : 0 ≤ 2*π := by positivity
    have y : ψ u ∈ Icc 0 (2*π) := ⟨le_of_not_ge (fun e => hu.1.not_ge
      ((inv u hu 0 (left_mem_Icc.mpr p)).mp e)),
      (inv u hu _ (right_mem_Icc.mpr p)).mpr hu.2⟩
    rw [← cosine_slice y]
    apply setIntegral_congr_fun measurableSet_Ico
    intro t ht
    have lo := inv u hu t ⟨ht.1,by linarith [ht.2,pi_pos]⟩
    have hi := inv u hu (t+π) ⟨by linarith [ht.1,pi_pos],by linarith [ht.2]⟩
    have eq : u ∈ Ioc (D t) (D (t+π)) ↔ t ∈ Ico (ψ u - π) (ψ u) := by
      simp only [mem_Ioc, mem_Ico, sub_le_iff_le_add, ← hi, ← not_le, lo, and_comm]
    simp only [F, indicator_apply, eq]
  have right : (fun t => ∫ u, F u t ∂μ) =ᵐ[ν] fun t => cos t * diff D t := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have sub : Ioc (D t) (D (t+π)) ⊆ Ioc (D 0) (D (2*π)) :=
      Ioc_subset_Ioc (hm ht.1) (hm (by linarith [ht.2]))
    unfold F μ
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr sub, setIntegral_const,
      Real.volume_real_Ioc_of_le (hm (by linarith [pi_pos] : t ≤ t+π)), smul_eq_mul, mul_comm]
    rfl
  have e := integral_integral_swap (f := F) int
  rw [integral_congr_ae left, integral_congr_ae right] at e
  unfold ν at e
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le] at e
  exact e

end Period

end Matheron.Contact.Jumps
