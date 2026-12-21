import ZeroSector
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A bounded phase on one fixed-depth cap excludes cancellation.
The contraction estimate controls the discarded mass uniformly
in the real tilt. -/
open MeasureTheory Set Matheron.Contact.Oscillation
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Liu
local notation "Y" => EuclideanSpace ℝ (Fin 4)

private theorem cap_point {d t : ℝ} (near : d ≤ 512 → |t| ≤ 1/4) :
    (1/2) * Real.exp (-1*d) ≤ ((Real.exp (-1*d):ℂ) * E t).re +
      (1/64)*Real.exp (-(1/2)*d) := by
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have p := Real.exp_pos (-1*d)
  by_cases close : d ≤ 512
  · have h := E_lipschitz 0 t
    rw [show E 0 = 1 by simp [E],sub_zero] at h
    have low := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
    rw [Complex.sub_re,Complex.one_re] at low
    have le : 1/2 ≤ (E t).re := by linarith only [low,near close]
    linarith only [mul_le_mul_of_nonneg_left le p.le,Real.exp_pos (-(1/2)*d)]
  have low := (abs_le.mp ((Complex.abs_re_le_norm (E t)).trans_eq (norm_E t))).1
  have far : 128 * Real.exp (-1*d) ≤ Real.exp (-(1/2)*d) := by
    refine (mul_le_mul_of_nonneg_right (show 128 ≤ Real.exp (d/2) by
      linarith only [Real.add_one_le_exp (d/2),close]) p.le).trans_eq ?_
    rw [← Real.exp_add,show d/2 + -1*d = -(1/2)*d by ring]
  linarith only [mul_le_mul_of_nonneg_left low p.le,far,p]

theorem tilt_cap_ne {S : Set Y} (h : Body S) (u : Y) (F : Y → ℂ) (cf : Continuous F)
    (re : ∀ y, (F y).re = ⟪u,y⟫) (b : ℝ)
    (near : ∀ y ∈ S, Caps.depth h u y ≤ 512 → |b-(F y).im| ≤ 1/4) :
    (∫ y in S, Complex.exp (F y)) ≠ 0 := by
  let k := Caps.kernel h u
  let G (y : Y) := (k 1 y : ℂ) * E (b-(F y).im)
  have ik (s : ℝ) : IntegrableOn (k s) S volume :=
    (Caps.continuous h u s).continuousOn.integrableOn_compact h.compact
  have ig : IntegrableOn G S volume := (show Continuous G by
    unfold G E k Caps.kernel Caps.depth; fun_prop).continuousOn.integrableOn_compact h.compact
  intro zero
  have gz : (∫ y in S, G y) = 0 := by
    let c := -(h.support 0 u:ℂ) - (b:ℂ)*Complex.I
    rw [← mul_zero (Complex.exp c),← zero,← integral_const_mul]
    apply setIntegral_congr_fun h.compact.measurableSet
    intro y _
    change G y = Complex.exp c * Complex.exp (F y)
    unfold G k Caps.kernel Caps.depth E c
    rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
    congr 1
    rw [← re]
    push_cast
    linear_combination Complex.re_add_im (F y)
  have rz : (∫ y in S, (G y).re) = 0 := (integral_re ig).trans (congrArg Complex.re gz)
  have bound : (∫ y in S, 1/2 * k 1 y) ≤ ∫ y in S, (G y).re + 1/64 * k (1/2) y := by
    apply setIntegral_mono_on ((ik _).const_mul _) (ig.re.add ((ik _).const_mul _))
      h.compact.measurableSet
    intro y hy
    exact cap_point (near y hy)
  have ir : IntegrableOn (fun y => (G y).re) S volume := ig.re
  rw [integral_add ir ((ik (1/2)).const_mul (1/64)),integral_const_mul,
    integral_const_mul,rz,zero_add] at bound
  have pos : 0 < ∫ y in S, k 1 y := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) (ik 1)).mpr
    change 0 < (volume.restrict S) (Function.support (k 1))
    rw [show Function.support (k 1) = univ from
      eq_univ_of_forall fun _ => (Real.exp_pos _).ne',Measure.restrict_apply_univ]
    exact (isOpen_interior.measure_pos volume h.full).trans_le (measure_mono interior_subset)
  have dbl := Caps.doubling h u (1/2)
  rw [show (2:ℝ)*(1/2) = 1 by norm_num,finrank_euclideanSpace_fin] at dbl
  unfold k at bound pos
  linarith only [bound,dbl,pos]

end Matheron.Liu
