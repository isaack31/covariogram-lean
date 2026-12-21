import KernelBend

/-! A uniform lower bound for the transform of a represented profile.
The curvature measure may have infinite mass near zero. The affine
part of the profile is retained. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact

structure CurvatureProfile where
  m : ℝ
  b : ℝ
  κ : Measure ℝ
  base : 0 ≤ m
  slope : 0 ≤ b
  support : ∀ᵐ s ∂κ, 0 ≤ s
  moment : Integrable (fun s : ℝ => min 1 s) κ

namespace CurvatureProfile

variable (P : CurvatureProfile) {u η A δ : ℝ} {z : ℂ}

def height (t : ℝ) : ℝ := P.m + P.b*t + ∫ s : ℝ, min t s ∂P.κ

def transform (z : ℂ) : ℂ :=
  z * P.m + P.b + ∫ s : ℝ, 1 - Complex.exp (-(s:ℂ)*z) ∂P.κ

theorem hinge_integrable (pu : 0 ≤ u) (eu : u ≤ 1) :
    Integrable (fun s : ℝ => min u s) P.κ := by
  apply P.moment.mono' (by fun_prop)
  filter_upwards [P.support] with s ps
  rw [Real.norm_of_nonneg (le_min pu ps)]
  exact min_le_min_right _ eu

theorem kernel_integrable (hr : 0 ≤ z.re) (unit : ‖z‖ ≤ 1) :
    Integrable (fun s : ℝ => 1 - Complex.exp (-(s:ℂ)*z)) P.κ := by
  have cont : Continuous (fun s : ℝ => 1 - Complex.exp (-(s:ℂ)*z)) := by fun_prop
  refine (P.moment.const_mul 2).mono' cont.aestronglyMeasurable ?_
  filter_upwards [P.support] with s ps
  change ‖1 - Complex.exp (-(s:ℂ)*z)‖ ≤ 2 * min 1 s
  rcases le_total 1 s with big | small
  · have e : ‖Complex.exp (-(s:ℂ)*z)‖ ≤ 1 := by
      rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,Complex.neg_re,
        Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ps) hr
    rw [min_eq_left big]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  · have n : ‖-(s:ℂ)*z‖ ≤ s := by
      rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ps]
      exact mul_le_of_le_one_right ps unit
    rw [min_eq_right small,norm_sub_rev]
    exact (Complex.norm_exp_sub_one_le (n.trans small)).trans
      (mul_le_mul_of_nonneg_left n (by norm_num))

private theorem integrate_hinges (pη : 0 ≤ η) (eη : η ≤ 1) (hr : 0 ≤ z.re)
    (unit : ‖z‖ ≤ 1) (pu : 0 ≤ u) (eu : u ≤ 1) :
    η*‖z‖^2/4 * ((∫ s : ℝ, min u s ∂P.κ) - u * ∫ s : ℝ, min 1 s ∂P.κ) -
      η^2*‖z‖^2/2 * (∫ s : ℝ, min 1 s ∂P.κ) ≤
    testPart η z (∫ s : ℝ, 1 - Complex.exp (-(s:ℂ)*z) ∂P.κ) := by
  let f (s : ℝ) := 1 - Complex.exp (-(s:ℂ)*z)
  have int : Integrable f P.κ := P.kernel_integrable hr unit
  have ri : Integrable (fun s => (f s).re) P.κ := int.re
  have ii : Integrable (fun s => (f s).im) P.κ := int.im
  have re : (∫ s, (f s).re ∂P.κ) = (∫ s, f s ∂P.κ).re := integral_re int
  have im : (∫ s, (f s).im ∂P.κ) = (∫ s, f s ∂P.κ).im := integral_im int
  have hi := P.hinge_integrable pu eu
  have hu := P.moment.const_mul u
  have h := integral_mono_ae (((hi.sub hu).const_mul (η*‖z‖^2/4)).sub
    (P.moment.const_mul (η^2*‖z‖^2/2))) (ri.add (ii.const_mul (η*z.im)))
    (P.support.mono fun _ ps => hinge_estimate pη eη hr unit pu eu ps)
  simp only [Pi.sub_apply,Pi.add_apply] at h
  have diff : Integrable (fun s : ℝ => min u s - u * min 1 s) P.κ := hi.sub hu
  rw [integral_sub (diff.const_mul _) (P.moment.const_mul _),
    integral_const_mul,integral_sub hi hu,integral_const_mul,integral_const_mul,
    integral_add ri (ii.const_mul _),integral_const_mul,re,im] at h
  exact h

theorem projected_bound (pη : 0 ≤ η) (eη : η ≤ 1) (hr : 0 ≤ z.re)
    (unit : ‖z‖ ≤ 1) (pu : 0 ≤ u) (eu : u ≤ 1) :
    η*‖z‖^2/4 * (P.height u - u * P.height 1) - η^2*‖z‖^2/2 * P.height 1 ≤
      2 * ‖P.transform z‖ := by
  apply le_trans _ (testPart_le pη eη unit _)
  have i := P.integrate_hinges pη eη hr unit pu eu
  have r := (le_abs_self _).trans (z.abs_re_le_norm.trans unit)
  have re : η*z.re^2 ≤ z.re := by
    linarith only [mul_le_of_le_one_left hr ((mul_le_of_le_one_left hr eη).trans r)]
  have e : η*‖z‖^2/4 ≤ z.re + η*z.im*z.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    linarith only [re,hr,mul_nonneg pη (sq_nonneg z.im)]
  have m := P.base
  have b := P.slope
  have ex := mul_le_mul_of_nonneg_right e m
  have drop : 0 ≤ η*‖z‖^2/4 * (u*P.m) := by positivity
  have cost : 0 ≤ η^2*‖z‖^2/2 * (P.m+P.b) := by positivity
  unfold height transform
  simp only [testPart,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im] at i ⊢
  linarith only [i,b,ex,drop,cost]

/-- A fixed positive bend prevents cancellation even for purely imaginary z. -/
theorem transform_bound (pu : 0 ≤ u) (eu : u ≤ 1) (pδ : 0 < δ)
    (top : P.height 1 ≤ A) (bend : δ ≤ P.height u - u * P.height 1)
    (hr : 0 ≤ z.re) (unit : ‖z‖ ≤ 1) :
    δ^2 * ‖z‖^2 ≤ 64*A*‖P.transform z‖ := by
  have one : 0 ≤ P.height 1 := by
    have pos : 0 ≤ ∫ s : ℝ, min 1 s ∂P.κ :=
      integral_nonneg_of_ae (P.support.mono fun _ ps => le_min zero_le_one ps)
    unfold height
    exact add_nonneg (add_nonneg P.base (mul_nonneg P.slope zero_le_one)) pos
  have le : P.height u ≤ P.height 1 :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left eu P.slope))
      (integral_mono (P.hinge_integrable pu eu) P.moment (fun _ => min_le_min_right _ eu))
  have da := bend.trans ((sub_le_self _ (mul_nonneg pu one)).trans (le.trans top))
  have pa := pδ.trans_le da
  let η := δ/(4*A)
  have pe : 0 ≤ η := by unfold η; positivity
  have eη : η ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have i := P.projected_bound pe eη hr unit pu eu
  have d := mul_le_mul_of_nonneg_left bend (show 0 ≤ η*‖z‖^2/4 by positivity)
  have t := mul_le_mul_of_nonneg_left top (show 0 ≤ η^2*‖z‖^2/2 by positivity)
  have key : η*‖z‖^2/4 * δ - η^2*‖z‖^2/2 * A ≤ 2*‖P.transform z‖ := by
    linarith only [i,d,t]
  have eq : η*‖z‖^2/4 * δ - η^2*‖z‖^2/2 * A = δ^2*‖z‖^2/(32*A) := by
    unfold η
    field_simp
    ring
  rw [eq,div_le_iff₀ (by positivity)] at key
  linarith only [key]

end CurvatureProfile
end Matheron.Contact
