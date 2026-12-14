import CapContraction

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Caps

/-- A single contraction replaces integration over all dilates of the
cap. The constants are independent of its depth and normal. -/
theorem mass (hK : Body K) (u : E) {s t : ℝ} (hs : 0 ≤ s)
    (a : (2:ℝ) * 2 ^ Module.finrank ℝ E ≤ Real.exp (s*t)) :
    (∫ x in K, kernel hK u (2*s) x) ≤ 2 * volume.real (cap hK u t) := by
  let C := cap hK u t
  let N := (2:ℝ) ^ Module.finrank ℝ E
  have n : 0 < N := by unfold N; positivity
  have m : MeasurableSet C := (compact hK u t).measurableSet
  have i (b : ℝ) : IntegrableOn (kernel hK u b) K volume :=
    (continuous hK u b).continuousOn.integrableOn_compact hK.compact
  have j : IntegrableOn (C.indicator (fun _ => 1 : E → ℝ)) K volume :=
    (integrableOn_const hK.compact.measure_lt_top.ne).indicator m
  have b : 2*N * (∫ x in K, kernel hK u (2*s) x) ≤
      2*N * (∫ x in K, C.indicator (fun _ => (1:ℝ)) x) + (∫ x in K, kernel hK u s x) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add (j.const_mul _) (i s)]
    apply setIntegral_mono_on ((i _).const_mul _) ((j.const_mul _).add (i s))
      hK.compact.measurableSet
    intro x hx
    change 2*N * kernel hK u (2*s) x ≤
      2*N * C.indicator (fun _ => (1:ℝ)) x + kernel hK u s x
    by_cases h : x ∈ C
    · rw [indicator_of_mem h,mul_one]
      have k : kernel hK u (2*s) x ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by positivity)) (depth_nonneg hK u hx))
      exact le_add_of_le_of_nonneg (mul_le_of_le_one_right (by positivity) k)
        (Real.exp_pos _).le
    · rw [indicator_of_notMem h,mul_zero,zero_add]
      have l : t < depth hK u x := lt_of_not_ge (fun d => h ⟨hx,d⟩)
      apply le_trans (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le)
      change Real.exp (s*t) * Real.exp (-(2*s)*depth hK u x) ≤ Real.exp (-s * depth hK u x)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left l.le hs])
  rw [setIntegral_indicator m,inter_eq_self_of_subset_right (show C ⊆ K from inter_subset_left),
    setIntegral_const,smul_eq_mul,mul_one] at b
  have d : (∫ x in K, kernel hK u s x) ≤ N * ∫ x in K, kernel hK u (2*s) x :=
    doubling hK u s
  apply le_of_mul_le_mul_left _ n
  change _ ≤ N * (2 * volume.real C)
  linarith only [b,d]

end Caps

end Matheron
