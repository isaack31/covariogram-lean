import CapMass

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Caps

theorem localize (hK : Body K) {f : E → ℝ} (pos : ∀ x, 0 ≤ f x)
    (hi : ∀ v, IntegrableOn (fun y => Tilt v y * f y) K volume)
    {C : ℝ} (e : ∀ v, (∫ y in K, Tilt v y * f y) ≤ C * laplace K v)
    (u : E) {s t : ℝ} (hs : 0 ≤ s) :
    (∫ y in cap hK u t, f y) ≤
      Real.exp (s*t) * (C * ∫ y in K, kernel hK u s y) := by
  let T := cap hK u t
  let b := Real.exp (-s * hK.support 0 u)
  have he (y : E) : kernel hK u s y = b * Tilt (s • u) y := by
    unfold b kernel depth Tilt
    rw [real_inner_smul_left,← Real.exp_add]
    congr 1;ring
  have i : IntegrableOn f K volume := by
    simpa [Tilt] using hi 0
  have j : IntegrableOn (fun y => kernel hK u s y * f y) K volume := by
    simp_rw [he,mul_assoc]
    exact (hi _).const_mul _
  have minor : (∫ y in K, kernel hK u s y * f y) ≤ C * ∫ y in K, kernel hK u s y := by
    simp_rw [he,mul_assoc]
    rw [integral_const_mul,integral_const_mul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (e _) (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left minor (Real.exp_pos _).le)
  have m : MeasurableSet T := (compact hK u t).measurableSet
  have d : K ∩ T = T := inter_eq_self_of_subset_right inter_subset_left
  rw [← integral_const_mul,show cap hK u t = K ∩ T from d.symm,← setIntegral_indicator m]
  apply setIntegral_mono_on (i.indicator m) (j.const_mul _) hK.compact.measurableSet
  intro y _
  change T.indicator f y ≤ Real.exp (s*t) * (kernel hK u s y * f y)
  rw [← mul_assoc,kernel,← Real.exp_add]
  by_cases h : y ∈ T
  · rw [indicator_of_mem h]
    exact le_mul_of_one_le_left (pos y) (Real.one_le_exp_iff.mpr (by
      linarith only [mul_le_mul_of_nonneg_left h.2 hs]))
  · rw [indicator_of_notMem h]
    exact mul_nonneg (Real.exp_pos _).le (pos y)

/-- Every cap, including arbitrarily shallow caps, has bounded average
energy. No smoothness assumption and no choice of preferred directions. -/
theorem estimate (hK : Body K) {f : E → ℝ} (pos : ∀ x, 0 ≤ f x)
    (hi : ∀ v, IntegrableOn (fun y => Tilt v y * f y) K volume)
    {C : ℝ} (hc : 0 ≤ C) (e : ∀ v, (∫ y in K, Tilt v y * f y) ≤ C * laplace K v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : E, ∀ t : ℝ, 0 < t →
      (∫ y in cap hK u t, f y) ≤ B * volume.real (cap hK u t) := by
  let N := (2:ℝ) * 2 ^ Module.finrank ℝ E
  let a := Real.log N
  have hN : 1 < N := by
    have d := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := Module.finrank ℝ E)
    unfold N;linarith
  refine ⟨Real.exp (2*a) * (C*2),by positivity,fun u t ht => ?_⟩
  let s := a/t
  have hs : 0 < s := div_pos (Real.log_pos hN) ht
  have st : s*t = a := div_mul_cancel₀ _ ht.ne'
  have b : N ≤ Real.exp (s*t) := by rw [st,Real.exp_log (by linarith : 0 < N)]
  have l := localize hK pos hi e u (t := t) (show 0 ≤ 2*s by positivity)
  rw [mul_assoc, st] at l
  refine l.trans ?_
  rw [mul_assoc (Real.exp _),mul_assoc C]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mass hK u hs.le b) hc) (Real.exp_pos _).le

end Caps

end Matheron
