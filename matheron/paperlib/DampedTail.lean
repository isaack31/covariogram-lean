import SixthTail

/-! The variation of the real exponential is controlled on the scale of
the distance to the closer endpoint, uniformly in the damping rate. -/
open Set MeasureTheory Real
noncomputable section
namespace Matheron.Contact.Tangential

def damp (a x : ℝ) := exp (-(a*x))

variable {a W x : ℝ} {F : ℝ → ℝ}

private theorem damp_steps (ha : 0 ≤ a) (far : 2*π ≤ depth W x) :
    damp a x ≤ 1 ∧ |damp a (x-π)-damp a x| ≤ 2*(π/depth W x) ∧
    |damp a (x+π)-damp a x| ≤ 2*(π/depth W x) ∧
    damp a (x-π)+damp a (x+π)-2*damp a x ≤ 8*(π/depth W x)^2 := by
  let d := depth W x
  let e := π/d
  let u := exp (-(a*π))
  let z := a*(x-π)
  have pd : 0 < d := lt_of_lt_of_le (by positivity) far
  have dx : d ≤ x := min_le_left _ _
  have ep : 0 < e := div_pos pi_pos pd
  have ed : e*d = π := div_mul_cancel₀ _ pd.ne'
  have zp : 0 ≤ z := mul_nonneg ha (by linarith [pi_pos])
  have up : 0 < u := exp_pos _
  have u1 : u ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have small : 1-u ≤ 2*e*z := by
    have bd : 1-u ≤ a*π := by unfold u; linarith only [add_one_le_exp (-(a*π))]
    refine bd.trans ?_
    have m : d ≤ 2*(x-π) := by linarith
    unfold z
    calc
      _ = a * (e*d) := by rw [ed]
      _ ≤ a * (e*(2*(x-π))) := by gcongr
      _ = _ := by ring
  have L : damp a (x-π) = 1 / exp z := by rw [one_div,← exp_neg]; rfl
  have M : damp a x = u / exp z := by
    unfold damp u z
    rw [← exp_sub]
    ring_nf
  have H : damp a (x+π) = u^2 / exp z := by
    unfold damp u z
    rw [sq,← exp_add,← exp_sub]
    ring_nf
  have p := exp_pos z
  have first : (1-u)/exp z ≤ 2*e :=
    (div_le_iff₀ p).mpr (small.trans (mul_le_mul_of_nonneg_left
      (by linarith only [add_one_le_exp z]) (by positivity)))
  refine ⟨exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (pd.le.trans dx))),?_⟩
  rw [L,M,H,← sub_div,← sub_div,← add_div,← mul_div_assoc 2 u (exp z),← sub_div]
  have np := sub_nonneg.mpr u1
  rw [abs_of_nonneg (div_nonneg np p.le),abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith only [mul_nonneg up.le np] : u^2-u ≤ 0) p.le),← neg_div]
  refine ⟨first,(div_le_div_of_nonneg_right ?_ p.le).trans first,(div_le_iff₀ p).mpr ?_⟩
  · nlinarith only [sq_nonneg (1-u)]
  have fac : z^2 / 2 ≤ exp z := by
    simpa [Nat.factorial] using pow_div_factorial_le_exp z zp 2
  change _ ≤ 8*e^2*exp z
  linarith only [pow_le_pow_left₀ np small 2,mul_le_mul_of_nonneg_left fac (sq_nonneg e)]

namespace SixthRoot

theorem damped_neighbours (h : SixthRoot F W) (ha : 0 ≤ a) (far : 2*π ≤ depth W x) :
    -(63*(π/depth W x)*(6*F x^6)) ≤ damp a x*F x^6 - damp a (x+π)*F (x+π)^6 ∧
    -(63*(π/depth W x)*(6*F x^6)) ≤ damp a x*F x^6 - damp a (x-π)*F (x-π)^6 ∧
    -(62*(π/depth W x)^2*(6*F x^6)) ≤
      2*(damp a x*F x^6) - damp a (x+π)*F (x+π)^6 - damp a (x-π)*F (x-π)^6 := by
  obtain ⟨m1,hm,hp,h2⟩ := damp_steps ha far
  obtain ⟨p,n,s⟩ := h.variation (show π ≤ depth W x by linarith [pi_pos])
  let e := π/depth W x
  have m0 : 0 ≤ damp a x := (exp_pos _).le
  have pd : 0 < depth W x := by linarith [pi_pos]
  have lo : 0 ≤ e := (div_pos pi_pos pd).le
  have hi : e ≤ 1 := (div_le_one pd).mpr (by linarith [pi_pos])
  have g : 0 ≤ F x^6 := by positivity
  have side (y : ℝ) (q : |F y^6-F x^6| ≤ 63*e*F x^6)
      (mv : |damp a y-damp a x| ≤ 2*e) :
      -(63*e*(6*F x^6)) ≤ damp a x*F x^6 - damp a y*F y^6 ∧
      (damp a y-damp a x)*(F y^6-F x^6) ≤ 126*e^2*F x^6 := by
    have eg := mul_nonneg lo g
    have cross := (le_abs_self ((damp a y-damp a x)*(F y^6-F x^6))).trans
      ((abs_mul _ _).le.trans (mul_le_mul mv q (abs_nonneg _) (by positivity)))
    refine ⟨?_,by linarith only [cross]⟩
    linarith only [cross,mul_le_mul_of_nonneg_left (abs_le.mp q).2 m0,
      mul_le_mul_of_nonneg_right m1 eg,mul_le_mul_of_nonneg_right (abs_le.mp mv).2 g,
      mul_le_mul_of_nonneg_right hi eg,eg]
  obtain ⟨p₁,p₂⟩ := side (x+π) p hp
  obtain ⟨n₁,n₂⟩ := side (x-π) n hm
  refine ⟨p₁,n₁,?_⟩
  change -(62*e^2*F x^6) ≤ _ at s
  change _ ≤ 8*e^2 at h2
  change -(62*e^2*(6*F x^6)) ≤ _
  have t := mul_nonneg (sq_nonneg e) g
  linarith only [p₂,n₂,mul_le_mul_of_nonneg_right h2 g,
    mul_le_mul_of_nonneg_left s m0,mul_le_mul_of_nonneg_right m1 t,t]

theorem damped_middle {C R q : ℝ} (h : SixthRoot F W) (ha : 0 ≤ a)
    (i : Integrable (fun x => damp a x * F x^6))
    (hc : 0 ≤ C) (hR : 2*π ≤ R) (wide : 2*R+2*π ≤ W) (hq : q < 1)
    (env : ∀ x, R ≤ depth W x → F x^6 ≤ C*(depth W x)^q) :
    ‖middle (fun x => damp a x * F x^6) R (W-R)‖ ≤ edgeCost q * (6*C) * R^(q-1) := by
  refine middle_estimate_of (G := fun x => 6 * F x^6) i (by positivity)
    (by linarith [pi_pos]) wide hq ?_ (fun _ hx => h.damped_neighbours ha (hR.trans hx))
  intro x hx
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (env x hx) (by norm_num)

end SixthRoot
end Matheron.Contact.Tangential
