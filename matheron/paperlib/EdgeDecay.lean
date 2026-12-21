import FaceDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Riemann--Lebesgue along a progression for complex weights.
The underlying image measure has no singular part. -/
open Set MeasureTheory Filter
open scoped ENNReal Topology Real
noncomputable section
namespace Matheron.DoubleTilt.Turn.Edge

def freq (n : ℕ) : ℂ := (n:ℂ) * (π:ℂ) * Complex.I
def phase (n : ℕ) (t : ℝ) : ℂ := Complex.exp (freq n * (t:ℂ))

theorem norm_phase (n : ℕ) (t : ℝ) : ‖phase n t‖ = 1 := by
  simp [phase,freq,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem exp_freq (n : ℕ) : Complex.exp (freq n) = (-1:ℂ)^n := by
  rw [freq,mul_assoc,Complex.exp_nat_mul,Complex.exp_pi_mul_I]

theorem phase_shift (n : ℕ) (t : ℝ) :
    phase n (t-1) = (-1:ℂ)^n * Complex.exp (freq n * (t:ℂ)) := by
  rw [phase,Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one,Complex.exp_sub,
    exp_freq,div_eq_mul_inv,← inv_pow,inv_neg,inv_one,mul_comm]

theorem phase_face (n : ℕ) {h : ℝ} (hh : h = 1 ∨ h = -1) : phase n (h-1) = 1 := by
  rcases hh with rfl | rfl
  · simp [phase]
  rw [phase_shift,Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,Complex.exp_neg,
    exp_freq,mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))]

private theorem regular : Contact.Facet.Regular freq := by
  refine ⟨fun n => by simp [freq,Complex.mul_re,Complex.mul_im],.inr ⟨0,?_,?_⟩⟩
  · simpa only [freq,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.natCast_re,Complex.natCast_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,
      zero_add,add_zero,sub_zero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  have eq (n : ℕ) : |(freq n).im| = (n:ℝ)*π := by
    rw [show (freq n).im = (n:ℝ)*π by simp [freq,Complex.mul_re,Complex.mul_im],
      abs_of_nonneg (by positivity)]
  simp_rw [eq]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos

variable {μ : Measure ℝ} {a : ℝ → ℝ}

theorem integrable_phase (ma : Measurable a) {w : ℝ → ℂ}
    (iw : Integrable w μ) (n : ℕ) : Integrable (fun x => w x * phase n (a x)) μ := by
  have mp : Measurable (fun x => phase n (a x)) := by unfold phase; fun_prop
  refine iw.mono (iw.aestronglyMeasurable.mul mp.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,norm_phase,mul_one]

private theorem positive_weight (ma : Measurable a) (ac : μ.map a ≪ volume)
    (le : ∀ᵐ x ∂μ, a x ≤ 0) {w : ℝ → ℝ}
    (mw : Measurable w) (iw : Integrable w μ) (pos : ∀ x, 0 ≤ w x) :
    Tendsto (fun n => ∫ x, (w x:ℂ) * phase n (a x) ∂μ) atTop (𝓝 0) := by
  let ρ := fun x => ENNReal.ofReal (w x)
  let ν := μ.withDensity ρ
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity iw.lintegral_lt_top.ne
  have cont : ν.map a ≪ volume :=
    ((withDensity_absolutelyContinuous μ ρ).map ma).trans ac
  have neg : ∀ᵐ y ∂ν.map a, y ≤ 0 := by
    rw [ae_map_iff ma.aemeasurable measurableSet_Iic]
    exact (withDensity_absolutelyContinuous μ ρ).ae_le le
  refine (Contact.Facet.decay cont neg regular).congr fun n => ?_
  rw [integral_map ma.aemeasurable (by fun_prop)]
  unfold ν ρ
  rw [integral_withDensity_eq_integral_toReal_smul mw.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pos _),Complex.real_smul,phase]

private theorem real_weight (ma : Measurable a) (ac : μ.map a ≪ volume)
    (le : ∀ᵐ x ∂μ, a x ≤ 0) {w : ℝ → ℝ} (mw : Measurable w) (iw : Integrable w μ) :
    Tendsto (fun n => ∫ x, (w x:ℂ) * phase n (a x) ∂μ) atTop (𝓝 0) := by
  let p := fun x => max (w x) 0
  let q := fun x => max (-w x) 0
  have ip : Integrable p μ := iw.pos_part
  have iq : Integrable q μ := iw.neg.pos_part
  have t := (positive_weight ma ac le (by unfold p; fun_prop) ip (fun _ => le_max_right _ _)).sub
    (positive_weight ma ac le (by unfold q; fun_prop) iq (fun _ => le_max_right _ _))
  rw [sub_zero] at t
  refine t.congr fun n => ?_
  refine (integral_sub (integrable_phase ma ip.ofReal n)
    (integrable_phase ma iq.ofReal n)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  have eq : p x - q x = w x := by
    unfold p q
    rcases le_total (w x) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  change (p x:ℂ) * phase n (a x) - (q x:ℂ) * phase n (a x) = (w x:ℂ) * phase n (a x)
  rw [← sub_mul,← Complex.ofReal_sub,eq]

theorem decay (ma : Measurable a) (ac : μ.map a ≪ volume)
    (le : ∀ᵐ x ∂μ, a x ≤ 0) {w : ℝ → ℂ} (mw : Measurable w) (iw : Integrable w μ) :
    Tendsto (fun n => ∫ x, w x * phase n (a x) ∂μ) atTop (𝓝 0) := by
  have tr := real_weight ma ac le (Complex.measurable_re.comp mw) iw.re
  have ti := real_weight ma ac le (Complex.measurable_im.comp mw) iw.im
  have t := tr.add (ti.mul_const Complex.I)
  rw [zero_mul,add_zero] at t
  refine t.congr fun n => ?_
  rw [← integral_mul_const]
  refine (integral_add (integrable_phase ma iw.re.ofReal n)
    ((integrable_phase ma iw.im.ofReal n).mul_const Complex.I)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change ((w x).re:ℂ) * phase n (a x) + ((w x).im:ℂ) * phase n (a x) * Complex.I =
    w x * phase n (a x)
  rw [mul_right_comm _ _ Complex.I,← add_mul,Complex.re_add_im]

end Matheron.DoubleTilt.Turn.Edge
