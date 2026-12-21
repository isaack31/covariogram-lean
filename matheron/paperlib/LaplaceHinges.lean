import KernelProfiles
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! On the positive half-line, integrate the exponential over the
triangle 0 < u < t, with an optional cutoff on u. -/
open MeasureTheory Set Filter
noncomputable section
namespace Matheron.Contact

def decay (z : ℂ) (t : ℝ) : ℂ := Complex.exp (-z*t)

variable {z : ℂ}

theorem decay_integrable (hr : 0 < z.re) : IntegrableOn (decay z) (Ioi 0) :=
  integrableOn_exp_mul_complex_Ioi (by simpa using hr : (-z).re < 0) 0

theorem integral_decay (hr : 0 < z.re) :
    ∫ t in Ioi (0:ℝ), decay z t = 1/z := by
  unfold decay
  rw [integral_exp_mul_complex_Ioi (by simpa using hr : (-z).re < 0)]
  simp

private theorem triangle (hr : 0 < z.re) {S : Set ℝ} (sub : S ⊆ Ioi 0) :
    IntegrableOn (fun t => (volume.real (S ∩ Iio t) : ℂ) * decay z t) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (volume.real (S ∩ Iio t) : ℂ) * decay z t) =
      (∫ u in S, decay z u) / z := by
  let μ := (volume : Measure ℝ).restrict S
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (u t : ℝ) := (Ioi u).indicator (decay z) t
  have pos : ∀ᵐ u ∂μ, 0 < u := ae_restrict_of_ae_restrict_of_subset sub
    (ae_restrict_mem measurableSet_Ioi)
  have joint : Integrable (Function.uncurry F) (μ.prod ν) := by
    have meas : Measurable (Function.uncurry F) := by
      change Measurable ({p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => decay z p.2))
      exact (show Continuous (fun p : ℝ × ℝ => decay z p.2) by unfold decay; fun_prop).measurable.indicator
        (measurableSet_lt measurable_fst measurable_snd)
    apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun u => (decay_integrable hr).indicator measurableSet_Ioi,?_⟩
    have neg : -z.re < 0 := neg_lt_zero.mpr hr
    apply Integrable.congr (((integrableOn_exp_mul_Ioi neg 0).mono_set sub).div_const z.re)
    filter_upwards [pos] with u pu
    have eq (t : ℝ) :
        ‖F u t‖ = (Ioi u).indicator (fun t => Real.exp (-z.re*t)) t := by
      by_cases h : t ∈ Ioi u
      · simp [F,indicator_of_mem h,decay,Complex.norm_exp,Complex.mul_re]
      · simp [F,indicator_of_notMem h]
    change Real.exp (-z.re*u)/z.re = ∫ t in Ioi (0:ℝ), ‖F u t‖
    simp_rw [eq]
    rw [setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right pu.le,
      integral_exp_mul_Ioi neg,neg_div_neg_eq]
  have atU : (fun u => ∫ t, F u t ∂ν) =ᵐ[μ] fun u => decay z u / z := by
    filter_upwards [pos] with u pu
    unfold F ν decay
    rw [setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right pu.le,
      integral_exp_mul_complex_Ioi (by simpa using hr : (-z).re < 0),neg_div_neg_eq]
  have atT (t : ℝ) : (∫ u, F u t ∂μ) = (volume.real (S ∩ Iio t) : ℂ) * decay z t := by
    have eq (u : ℝ) : F u t = (Iio t).indicator (fun _ => decay z t) u := by
      simp only [F,indicator_apply,mem_Ioi,mem_Iio]
    unfold μ
    simp_rw [eq]
    rw [setIntegral_indicator measurableSet_Iio,setIntegral_const,Complex.real_smul]
  refine ⟨joint.integral_prod_right.congr (Eventually.of_forall atT),?_⟩
  have eq := integral_integral_swap (f := F) joint
  rw [integral_congr_ae atU,integral_div] at eq
  simp_rw [atT] at eq
  exact eq.symm

theorem laplace_linear (hr : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ) * decay z t) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (t:ℂ) * decay z t) = 1/z^2 := by
  obtain ⟨int,eq⟩ := triangle hr (Subset.rfl : Ioi (0:ℝ) ⊆ Ioi 0)
  have ae : (fun t => (volume.real (Ioi 0 ∩ Iio t) : ℂ)*decay z t) =ᵐ[volume.restrict (Ioi 0)]
      fun t => (t:ℂ)*decay z t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t pt
    rw [Ioi_inter_Iio,measureReal_def,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (le_of_lt pt)]
  rw [integral_decay hr,integral_congr_ae ae] at eq
  exact ⟨int.congr ae,by rw [eq,sq,div_mul_eq_div_div]⟩

theorem laplace_hinge (hr : 0 < z.re) {s : ℝ} (ps : 0 ≤ s) :
    z^2 * (∫ t in Ioi (0:ℝ), (min t s : ℝ) * decay z t) = 1 - Complex.exp (-(s:ℂ)*z) := by
  have nz : z ≠ 0 := by intro e; simp [e] at hr
  obtain ⟨_,eq⟩ := triangle hr (show Ioc 0 s ⊆ Ioi 0 from fun _ h => h.1)
  have ae : (fun t => (volume.real (Ioc 0 s ∩ Iio t) : ℂ)*decay z t) =ᵐ[volume.restrict (Ioi 0)]
      fun t => (min t s : ℝ)*decay z t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t pt
    have lo : Ioo 0 (min t s) ⊆ Ioc 0 s ∩ Iio t :=
      fun _ h => ⟨⟨h.1,(lt_min_iff.mp h.2).2.le⟩,(lt_min_iff.mp h.2).1⟩
    have hi : Ioc 0 s ∩ Iio t ⊆ Ioc 0 (min t s) :=
      fun _ h => ⟨h.1.1,le_min (le_of_lt h.2) h.1.2⟩
    have cut : volume (Ioc 0 s ∩ Iio t) = ENNReal.ofReal (min t s) :=
      le_antisymm ((measure_mono hi).trans_eq (by rw [Real.volume_Ioc,sub_zero]))
        (le_trans (by rw [Real.volume_Ioo,sub_zero]) (measure_mono lo))
    rw [measureReal_def,cut,ENNReal.toReal_ofReal (le_min (le_of_lt pt) ps)]
  rw [integral_congr_ae ae,← intervalIntegral.integral_of_le ps] at eq
  rw [eq]
  unfold decay
  rw [integral_exp_mul_complex (neg_ne_zero.mpr nz),Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,neg_mul,neg_mul,mul_comm z (s:ℂ)]
  field_simp
  ring

end Matheron.Contact
