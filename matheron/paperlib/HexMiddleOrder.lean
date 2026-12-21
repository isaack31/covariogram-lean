import HexMiddle
import SineTurns

/-! At an even level, the restriction to the angular variable
has a zero of exact order two. Its leading factor is nonzero. -/
open Filter
noncomputable section
namespace Matheron.DoubleTilt.Turn

private theorem angular_eq {j : ℕ} (ev : Even j) (b : ℂ) :
    (hexLevel j)^2*(1-b^2)*hexMoment b (hexLevel j) =
      -8 * Complex.sin (hexLevel j*b/4)^2 := by
  let T := hexLevel j
  have p : Complex.cos (T*(1+b)/2) = Complex.cos (T*b/2) := by
    rw [show T*(1+b)/2 = T/2 + T*b/2 by ring,Complex.cos_add]
    rw [show Complex.cos (T/2) = 1 from hexLevel_even ev,
      show Complex.sin (T/2) = 0 from hexLevel_sin j,one_mul,zero_mul,sub_zero]
  have q : Complex.cos (T*(1-b)/2) = Complex.cos (T*b/2) := by
    rw [show T*(1-b)/2 = T/2 - T*b/2 by ring,Complex.cos_sub]
    rw [show Complex.cos (T/2) = 1 from hexLevel_even ev,
      show Complex.sin (T/2) = 0 from hexLevel_sin j,one_mul,zero_mul,add_zero]
  have c : Complex.cos (T*b/2) = 1 - 2*Complex.sin (T*b/4)^2 := by
    rw [show T*b/2 = 2*(T*b/4) by ring,Complex.cos_two_mul']
    linear_combination Complex.sin_sq_add_cos_sq (T*b/4)
  rw [hexMoment_value,hexLevel_cos,p,q,c]
  ring

theorem hex_angular {j : ℕ} (pj : 0 < j) (ev : Even j) {F : ℂ → ℂ}
    (df : Differentiable ℂ F) {c : ℂ} (nc : c ≠ 0)
    (form : ∀ b, F b = c * hexMoment b (hexLevel j)) :
    analyticOrderNatAt F 0 = 2 := by
  let D := fun b : ℂ => hexLevel j ^ 2 * (1-b^2)
  let g := fun b : ℂ => -8*c*(hexLevel j / 4 * sinc (hexLevel j*b/4))^2
  have hd : AnalyticAt ℂ D 0 := (show Differentiable ℂ D by unfold D; fun_prop).analyticAt _
  have nd : D 0 ≠ 0 := by simp [D,hexLevel_ne pj]
  have ag : AnalyticAt ℂ g 0 := by
    have ds : Differentiable ℂ sinc := fun z =>
      ((Complex.differentiable_sin.analyticAt z).dslope 0).differentiableAt
    exact (show Differentiable ℂ g by unfold g; fun_prop).analyticAt _
  have ng : g 0 ≠ 0 := by
    simp only [g,mul_zero,zero_div,sinc_zero,mul_one]
    exact mul_ne_zero (mul_ne_zero (by norm_num) nc)
      (pow_ne_zero _ (div_ne_zero (hexLevel_ne pj) (by norm_num)))
  have eq (b : ℂ) : (D * F) b = (b-0)^2 • g b := by
    have h := angular_eq ev b
    rw [← sinc_eq] at h
    rw [Pi.mul_apply,form,smul_eq_mul]
    unfold D g
    linear_combination c * h
  have h := ((hd.mul (df.analyticAt 0)).analyticOrderAt_eq_natCast (n := 2)).mpr
    ⟨g,ag,ng,Eventually.of_forall eq⟩
  rw [analyticOrderAt_mul hd (df.analyticAt 0),analyticOrderAt_eq_zero.mpr (Or.inr nd),
    zero_add] at h
  rw [analyticOrderNatAt,h,ENat.toNat_natCast]

end Matheron.DoubleTilt.Turn
