import TangentProfiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A quantitative separation for the kernel of a concave chord profile.
The same real linear functional controls both short and long hinges. -/
noncomputable section
namespace Matheron.Contact

def testPart (η : ℝ) (z w : ℂ) : ℝ := w.re + η*z.im*w.im

private theorem sine_product {s b : ℝ} (ps : 0 ≤ s) (small : |s*b| ≤ 1) :
    s*b^2/2 ≤ b * Real.sin (s*b) := by
  have pos (x : ℝ) (p : 0 ≤ x) (q : s*x ≤ 1) :
      s*x^2/2 ≤ x * Real.sin (s*x) := by
    have h := mul_nonneg ps p
    have le : (s*x)^2 ≤ 1 := by nlinarith
    have l : s*x/2 ≤ Real.sin (s*x) := by
      nlinarith [Real.sin_ge_sub_cube h,mul_le_mul_of_nonneg_right le h]
    linarith only [mul_le_mul_of_nonneg_left l p]
  rcases le_total 0 b with h | h
  · exact pos b h ((le_abs_self _).trans small)
  · simpa only [neg_sq,mul_neg,Real.sin_neg,neg_mul,neg_neg] using
      pos (-b) (neg_nonneg.mpr h) (by linarith [(abs_le.mp small).1])

private theorem damp {x : ℝ} (nonneg : 0 ≤ x) (small : x ≤ 1) :
    x/2 ≤ 1 - Real.exp (-x) := by
  have h : Real.exp (-x)*(x+1) ≤ 1 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact Real.add_one_le_exp x
  have lo : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left small (sub_nonneg.mpr lo)]

variable {η s u : ℝ} {z : ℂ}

private theorem short_hinge (pη : 0 ≤ η) (eη : η ≤ 1) (hr : 0 ≤ z.re)
    (unit : ‖z‖ ≤ 1) (ps : 0 ≤ s) (small : s ≤ 1) :
    η*‖z‖^2/4*s ≤ testPart η z (1 - Complex.exp (-(s:ℂ)*z)) := by
  have re := (le_abs_self _).trans (z.abs_re_le_norm.trans unit)
  have im := z.abs_im_le_norm.trans unit
  let d := Real.exp (-(s*z.re))
  have pd : 0 ≤ d := (Real.exp_pos _).le
  have ed : d ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ps hr))
  have h : s*z.re/2 ≤ 1-d := damp (mul_nonneg ps hr) ((mul_le_of_le_one_left hr small).trans re)
  have c := mul_le_of_le_one_right pd (Real.cos_le_one (s*z.im))
  have w := sine_product (b := z.im) ps (by
    rw [abs_mul,abs_of_nonneg ps]
    exact (mul_le_of_le_one_left (abs_nonneg _) small).trans im)
  have t := mul_le_mul_of_nonneg_left w (mul_nonneg pη pd)
  have q : η*s*z.im^2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left ps eη).trans small)).trans
      ((sq_le_one_iff_abs_le_one _).mpr im)
  have r : η*s*z.re^2 ≤ s*z.re := by
    have l := (mul_le_of_le_one_left hr eη).trans re
    linarith only [mul_le_of_le_one_right (mul_nonneg ps hr) l]
  have v := mul_le_of_le_one_right (sub_nonneg.mpr ed) q
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [testPart,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,
    Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    add_zero,neg_mul,Real.sin_neg,Real.cos_neg]
  unfold d at c h t v
  linarith only [c,h,t,v,r,mul_nonneg (mul_nonneg pη ps) (sq_nonneg z.im)]

theorem testPart_le (pη : 0 ≤ η) (eη : η ≤ 1) (unit : ‖z‖ ≤ 1) (w : ℂ) :
    testPart η z w ≤ 2*‖w‖ := by
  have q := (le_abs_self (η*z.im*w.im)).trans (show |η*z.im*w.im| ≤ ‖w‖ by
    rw [abs_mul,abs_mul,abs_of_nonneg pη]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) eη).trans (z.abs_im_le_norm.trans unit))).trans w.abs_im_le_norm)
  unfold testPart
  linarith only [q,(le_abs_self _).trans w.abs_re_le_norm]

theorem hinge_estimate (pη : 0 ≤ η) (eη : η ≤ 1) (hr : 0 ≤ z.re)
    (unit : ‖z‖ ≤ 1) (pu : 0 ≤ u) (eu : u ≤ 1) (ps : 0 ≤ s) :
    η*‖z‖^2/4 * (min u s - u * min 1 s) - η^2*‖z‖^2/2 * min 1 s ≤
      testPart η z (1 - Complex.exp (-(s:ℂ)*z)) := by
  rcases le_total s 1 with small | big
  · rw [min_eq_right small]
    apply le_trans _ (short_hinge pη eη hr unit ps small)
    exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (mul_nonneg pu ps)).trans (min_le_right _ _)) (by positivity))
  · rw [min_eq_left big,min_eq_left (eu.trans big),mul_one,sub_self,mul_zero,zero_sub,mul_one]
    let w := 1 - Complex.exp (-(s:ℂ)*z)
    have hb : ‖1-w‖ ≤ 1 := by
      rw [show 1-w = Complex.exp (-(s:ℂ)*z) by simp [w],Complex.norm_exp,
        Real.exp_le_one_iff,Complex.mul_re,Complex.neg_re,Complex.neg_im,
        Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ps) hr
    have sq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im] at sq
    change _ ≤ testPart η z w
    rw [Complex.sq_norm,Complex.normSq_apply,testPart]
    linarith only [sq,sq_nonneg w.re,sq_nonneg (w.im+η*z.im),sq_nonneg (η*z.re)]

end Matheron.Contact
