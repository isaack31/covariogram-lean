import ChordDensity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Comparing chord transforms between consecutive poles.
We integrate a bound on secant slopes. This only uses the first moment
of the slope drops, even when their total mass is infinite. -/
open Set Real MeasureTheory
noncomputable section
namespace Matheron.Corner

variable {ρ : Measure ℝ} {a c t u : ℝ}

theorem chord_diff_integrable (hi : Integrable (fun a : ℝ => 1-a) ρ) (t : ℝ) :
    Integrable (fun a => cos (t*a) - cos t) ρ := by
  refine (hi.const_mul t).mono (by fun_prop : Continuous (fun a => cos (t*a) - cos t)).aestronglyMeasurable ?_
  filter_upwards with a
  simpa only [Real.norm_eq_abs,show t*(1-a)=t-t*a by ring,abs_sub_comm t (t*a)] using
    abs_cos_sub_cos_le (t*a) t

theorem chord_moment_pos (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (mass : 0 < ρ (Ico 0 1)) :
    0 < ∫ a, 1-a ∂ρ := by
  have pos : 0 ≤ᵐ[ρ] fun a : ℝ => 1-a := by
    filter_upwards [supp] with a ha
    exact sub_nonneg.mpr ha.2
  exact (integral_pos_iff_support_of_nonneg_ae pos hi).mpr
    (mass.trans_le (measure_mono fun a ha => (sub_pos.mpr ha.2).ne'))

private theorem second_sine (ht : t ∈ Ioo π (2*π)) : sin t < 0 := by
  have h := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.1) (by linarith only [ht.2])
  rwa [sin_sub_pi,neg_pos] at h

private def kernel (a t : ℝ) := (cos (t*a) - cos t)/sin t

private def kernelSlope (a t : ℝ) :=
  (1-cos (t*a)*cos t-a*sin (t*a)*sin t)/sin t^2

private theorem kernel_deriv (a : ℝ) (ht : sin t ≠ 0) :
    HasDerivAt (kernel a) (kernelSlope a t) t := by
  have h := ((((hasDerivAt_id' t).mul_const a).cos.sub (hasDerivAt_cos t)).div
    (hasDerivAt_sin t) ht)
  unfold kernelSlope
  convert h using 1
  · rfl
  apply congrArg (fun z : ℝ => z / sin t^2)
  simp only [Pi.sub_apply]
  linarith only [sin_sq_add_cos_sq t]

private theorem kernel_lower (ha : a ∈ Icc (0:ℝ) 1) (ht : sin t ≠ 0) :
    (1-a)/2 ≤ kernelSlope a t := by
  unfold kernelSlope
  apply (le_div_iff₀ (sq_pos_of_ne_zero ht)).mpr
  linarith only [sin_sq_add_cos_sq t,sin_sq_add_cos_sq (t*a),
    sq_nonneg (cos (t*a)-cos t),sq_nonneg (sin (t*a)-a*sin t),
    mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)) (sq_nonneg (sin t))]

private theorem kernel_secant (ha : a ∈ Icc (0:ℝ) 1)
    (away : ∀ s ∈ Icc t u, sin s ≠ 0) (lt : t < u) :
    (1-a)*((u-t)/2) ≤ kernel a u - kernel a t := by
  have d : ∀ s ∈ Icc t u, HasDerivAt (kernel a) (kernelSlope a s) s :=
    fun s hs => kernel_deriv a (away s hs)
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope (kernel a) (kernelSlope a) lt
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => d s (Ioo_subset_Icc_self hs))
  have low := kernel_lower ha (away s (Ioo_subset_Icc_self hs))
  rw [eq] at low
  linarith only [(le_div_iff₀ (sub_pos.mpr lt)).mp low]

variable [SFinite ρ]

theorem chord_positive (hc : 0 ≤ c) (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (mass : 0 < ρ (Ico 0 1))
    (ht : t ∈ Ioc (0:ℝ) π) : 0 < (chordRay ρ c t).re := by
  let F (a : ℝ) := cos (t*a) - cos t
  have nn : 0 ≤ᵐ[ρ] F := by
    filter_upwards [supp] with a ha
    exact sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ht.1.le ha.1) ht.2
      (mul_le_of_le_one_right ht.1.le ha.2))
  have sub : Ico (0:ℝ) 1 ⊆ Function.support F := by
    intro a ha
    exact (sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg ht.1.le ha.1) ht.2
      (mul_lt_of_lt_one_right ht.1 ha.2))).ne'
  have ip := (integral_pos_iff_support_of_nonneg_ae nn (chord_diff_integrable hi t)).mpr
    (mass.trans_le (measure_mono sub))
  refine pos_of_mul_pos_right ?_ (sq_nonneg t)
  rw [chord_transform c hi supp t ht.1.ne']
  exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc) ht.1.le)
    (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2)) (mul_pos zero_lt_two ip)

def chordQuotient (ρ : Measure ℝ) (c t : ℝ) :=
  t^2 * (chordRay ρ c t).re / (2*sin t)

private theorem quotient_eq (c : ℝ) (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (ht : sin t ≠ 0) :
    chordQuotient ρ c t = c*t + ∫ a, kernel a t ∂ρ := by
  unfold chordQuotient kernel
  have nz : t ≠ 0 := by rintro rfl; exact ht sin_zero
  rw [chord_transform c hi supp t nz,integral_div]
  field_simp

theorem chord_secant_of_no_pole (c : ℝ) (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1)
    (away : ∀ s ∈ Icc t u, sin s ≠ 0) (lt : t < u) :
    (c+(∫ a, 1-a ∂ρ)/2)*(u-t) ≤ chordQuotient ρ c u - chordQuotient ρ c t := by
  have i (s : ℝ) : Integrable (fun a => kernel a s) ρ := (chord_diff_integrable hi s).div_const _
  have estimate := integral_mono_ae (hi.mul_const ((u-t)/2)) ((i u).sub (i t))
    (show (fun a : ℝ => (1-a)*((u-t)/2)) ≤ᵐ[ρ] (fun a => kernel a u - kernel a t) by
      filter_upwards [supp] with a ha
      exact kernel_secant ha away lt)
  simp only [Pi.sub_apply] at estimate
  rw [integral_mul_const,integral_sub (i u) (i t)] at estimate
  rw [quotient_eq c hi supp (away u (right_mem_Icc.mpr lt.le)),
    quotient_eq c hi supp (away t (left_mem_Icc.mpr lt.le))]
  linarith only [estimate]

theorem chord_secant (c : ℝ) (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Ioo π (2*π)) (hu : u ∈ Ioo π (2*π)) (lt : t < u) :
    (c+(∫ a, 1-a ∂ρ)/2)*(u-t) ≤ chordQuotient ρ c u - chordQuotient ρ c t := by
  exact chord_secant_of_no_pole c hi supp
    (fun _ hs => (second_sine ⟨ht.1.trans_le hs.1,hs.2.trans_lt hu.2⟩).ne) lt

end Matheron.Corner
