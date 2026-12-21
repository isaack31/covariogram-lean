import HexMomentValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! In the middle direction a zero corresponds to cos(t/2) equal
to 1 or -1/2. The real part distinguishes the two kinds of disks. -/
open Set Metric
open scoped Real
noncomputable section
namespace Matheron.DoubleTilt.Turn

def hexLevel (j : ℕ) : ℂ := 2*j*π

theorem hexLevel_ne {j : ℕ} (pj : 0 < j) : hexLevel j ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr pj.ne'))
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

theorem hexLevel_sin (j : ℕ) : Complex.sin (hexLevel j / 2) = 0 := by
  rw [show hexLevel j / 2 = (j:ℂ)*π by unfold hexLevel; ring,Complex.sin_nat_mul_pi]

theorem hexLevel_cos (j : ℕ) : Complex.cos (hexLevel j) = 1 := by
  rw [show hexLevel j = (j:ℂ)*(2*π) by unfold hexLevel; ring,Complex.cos_nat_mul_two_pi]

theorem hexLevel_even {j : ℕ} (ev : Even j) : Complex.cos (hexLevel j / 2) = 1 := by
  obtain ⟨n,rfl⟩ := ev
  rw [show hexLevel (n+n) / 2 = (n:ℂ)*(2*π) by unfold hexLevel; push_cast; ring,
    Complex.cos_nat_mul_two_pi]

private theorem hexLevel_odd {j : ℕ} (odd : Odd j) : Complex.cos (hexLevel j / 2) = -1 := by
  obtain ⟨n,rfl⟩ := odd
  rw [show hexLevel (2*n+1) / 2 = (n:ℂ)*(2*π)+π by unfold hexLevel; push_cast; ring,
    Complex.cos_nat_mul_two_pi_add_pi]

private theorem half_angle {z : ℂ} (hz : z ∈ ball (0:ℂ) π) : |(z/2).re| < π/2 := by
  have h : ‖z‖ < π := by simpa only [mem_ball,dist_zero_right] using hz
  refine (Complex.abs_re_le_norm _).trans_lt ?_
  rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  exact div_lt_div_of_pos_right h (by norm_num)

private theorem cos_positive {z : ℂ} (hz : z ∈ ball (0:ℂ) π) :
    0 < (Complex.cos (z/2)).re := by
  have h := Real.cos_pos_of_mem_Ioo (abs_lt.mp (half_angle hz))
  rw [Complex.cos_eq,← Complex.ofReal_cos,← Complex.ofReal_cosh,
    ← Complex.ofReal_sin,← Complex.ofReal_sinh,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,sub_zero]
  exact mul_pos h (Real.cosh_pos _)

private theorem cos_unique {z : ℂ} (hz : z ∈ ball (0:ℂ) π)
    (h : Complex.cos (z/2) = 1) : z = 0 := by
  obtain ⟨n,hn⟩ := Complex.cos_eq_one_iff.mp h
  have eq : (((z/2).re:ℝ):ℂ) = z/2 := by
    rw [← hn]
    simp [Complex.mul_re]
  have c : Real.cos (z/2).re = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_cos,eq,h,Complex.ofReal_one]
  obtain ⟨lo,hi⟩ := abs_lt.mp (half_angle hz)
  have zero := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith only [lo,Real.pi_pos] :
    -(2*π) < (z/2).re) (by linarith only [hi,Real.pi_pos])).mp c
  rw [zero,Complex.ofReal_zero] at eq
  exact (div_eq_zero_iff.mp eq.symm).resolve_right (by norm_num)

private theorem middle_eq {F : ℂ → ℂ} {T c : ℂ}
    (form : ∀ z, F z = c * hexMoment 0 (T+z)) (z : ℂ) :
    (T+z)^2 * F z = 4*c*(Complex.cos ((T+z)/2) - Complex.cos (T+z)) := by
  rw [form]
  linear_combination c * hexMoment_zero (T+z)

private theorem middle_cases {F : ℂ → ℂ} {T c : ℂ} (nc : c ≠ 0)
    (form : ∀ z, F z = c * hexMoment 0 (T+z)) {z : ℂ} (hit : F z = 0) :
    Complex.cos ((T+z)/2) = 1 ∨ 1 + 2*Complex.cos ((T+z)/2) = 0 := by
  have h := middle_eq form z
  rw [hit,mul_zero] at h
  have m := (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (by norm_num) nc)
  have dt := Complex.cos_two_mul ((T+z)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)] at dt
  rw [dt] at m
  rw [← sub_eq_zero,← mul_eq_zero]
  linear_combination -m

private theorem middle_deriv {F : ℂ → ℂ} {T c : ℂ} (df : Differentiable ℂ F)
    (form : ∀ z, F z = c * hexMoment 0 (T+z)) {z : ℂ} (hit : F z = 0) :
    (T+z)^2 * deriv F z =
      2*c * (4*Complex.cos ((T+z)/2)-1) * Complex.sin ((T+z)/2) := by
  have dt := (hasDerivAt_id' z).const_add T
  have d := (dt.fun_pow 2).mul (df z).hasDerivAt
  have eq : ((fun w => (T+w)^2) * F) =
      fun w => 4*c*(Complex.cos ((T+w)/2) - Complex.cos (T+w)) := funext (middle_eq form)
  rw [eq] at d
  have h := d.unique ((((dt.div_const 2).ccos).sub dt.ccos).const_mul (4*c))
  have ds := Complex.sin_two_mul ((T+z)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)] at ds
  rw [hit,mul_zero,zero_add,ds] at h
  rw [h]
  ring

theorem hex_radial {j : ℕ} (pj : 0 < j) {F : ℂ → ℂ} (df : Differentiable ℂ F)
    {c : ℂ} (nc : c ≠ 0) (form : ∀ z, F z = c * hexMoment 0 (hexLevel j+z)) :
    (Odd j → ∀ z ∈ ball (0:ℂ) π, F z = 0 → deriv F z ≠ 0) ∧
    (Even j → ∀ z ∈ ball (0:ℂ) π, F z = 0 → z = 0) ∧
    (Even j → deriv F 0 = 0) := by
  have cos (z : ℂ) : Complex.cos ((hexLevel j+z)/2) =
      Complex.cos (hexLevel j/2) * Complex.cos (z/2) := by
    rw [add_div,Complex.cos_add,hexLevel_sin,zero_mul,sub_zero]
  refine ⟨?_,?_,?_⟩
  · intro odd z hz hit
    rcases middle_cases nc form hit with a|a
    · rw [cos,hexLevel_odd odd,neg_one_mul] at a
      have h := congrArg Complex.re a
      rw [Complex.neg_re,Complex.one_re] at h
      linarith only [h,cos_positive hz]
    have val : Complex.cos ((hexLevel j+z)/2) = -1/2 := by linear_combination a/2
    have nz : Complex.sin ((hexLevel j+z)/2) ≠ 0 := by
      intro eq
      have h := Complex.sin_sq_add_cos_sq ((hexLevel j+z)/2)
      rw [val,eq] at h
      norm_num at h
    have d := middle_deriv df form hit
    rw [val] at d
    intro h
    rw [h,mul_zero] at d
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) nc)
      (by norm_num : (4:ℂ)*(-1/2)-1 ≠ 0)) nz d.symm
  · intro ev z hz hit
    rcases middle_cases nc form hit with a|a
    · rw [cos,hexLevel_even ev,one_mul] at a
      exact cos_unique hz a
    rw [cos,hexLevel_even ev,one_mul,two_mul] at a
    have h := congrArg Complex.re a
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at h
    linarith only [h,cos_positive hz]
  intro ev
  have hit : F 0 = 0 := by
    have h := middle_eq form 0
    rw [add_zero,hexLevel_even ev,hexLevel_cos,sub_self,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hexLevel_ne pj))
  have h := middle_deriv df form hit
  rw [add_zero,hexLevel_sin,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hexLevel_ne pj))

end Matheron.DoubleTilt.Turn
