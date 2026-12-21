import KernelProfiles

/-! A sequence may change both its curvature measure and its frequency.
Only the transform has to converge. A common two-height test suffices. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.CurvatureProfile

variable {V A c : ℝ}

theorem bend_gap (hv : 2 ≤ V) (gap : A < V*c) :
    0 < c/V^8 - (1/V^9)*A := by
  have v : 0 < V := by linarith
  rw [sub_pos,one_div,inv_mul_eq_div,div_lt_div_iff₀ (by positivity) (by positivity)]
  exact (mul_lt_mul_of_pos_right gap (by positivity : 0 < V^8)).trans_eq (by ring)

theorem two_heights (P : CurvatureProfile) (hv : 2 ≤ V)
    (gap : A < V*c) (top : P.height 1 ≤ A) (bot : c/V^8 ≤ P.height (1/V^9))
    {z : ℂ} (hr : 0 ≤ z.re) (unit : ‖z‖ ≤ 1) :
    (c/V^8 - (1/V^9)*A)^2 * ‖z‖^2 ≤ 64*A*‖P.transform z‖ := by
  have v : 1 ≤ V := by linarith
  have pos : 0 < V := by linarith
  exact P.transform_bound (u := 1/V^9) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact one_le_pow₀ v))
    (bend_gap hv gap) top (sub_le_sub bot (mul_le_mul_of_nonneg_left top (by positivity))) hr unit

theorem limit_nonzero (P : ℕ → CurvatureProfile) (z : ℕ → ℂ) {J : ℂ} {γ : ℝ}
    (hv : 2 ≤ V) (gap : A < V*c) (pg : 0 < γ)
    (bounds : ∀ᶠ i in atTop, (P i).height 1 ≤ A ∧ c/V^8 ≤ (P i).height (1/V^9) ∧
      0 ≤ (z i).re ∧ γ ≤ ‖z i‖ ∧ ‖z i‖ ≤ 1)
    (lim : Tendsto (fun i => (P i).transform (z i)) atTop (𝓝 J)) : J ≠ 0 := by
  have h : (c/V^8 - (1/V^9)*A)^2 * γ^2 ≤ 64*A*‖J‖ := by
    apply ge_of_tendsto (lim.norm.const_mul (64*A))
    filter_upwards [bounds] with i hi
    obtain ⟨t,b,r,l,u⟩ := hi
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pg.le l 2) (sq_nonneg _)).trans
      ((P i).two_heights hv gap t b r u)
  intro e
  rw [e,norm_zero,mul_zero] at h
  exact h.not_gt (mul_pos (pow_pos (bend_gap hv gap) _) (pow_pos pg _))

end Matheron.Contact.CurvatureProfile
