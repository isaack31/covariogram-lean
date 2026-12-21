import DiscLog

/-! A zero-free polynomial deformation of 1 moves slowly in the
holomorphic variable on any segment with a wide neighbourhood. -/
open Set Filter Metric Polynomial
open scoped Topology Real
noncomputable section
namespace Matheron.Boundary

theorem log_speed {L : ℂ → ℂ} {x : ℂ} {R B : ℝ} (pr : 0 < R)
    (an : ∀ z ∈ closedBall x R, DifferentiableAt ℂ L z)
    (bd : ∀ z ∈ closedBall x R, |(L z).im| ≤ B) :
    ‖deriv L x‖ ≤ Real.exp (2*B) / R := by
  let G (z : ℂ) := Complex.exp (Complex.I * (L z - L x))
  have dg (z) (hz : z ∈ closedBall x R) : DifferentiableAt ℂ G z :=
    (((an z hz).sub_const _).const_mul _).cexp
  have der : HasDerivAt G (Complex.I * deriv L x) x := by
    have d := ((((an x (mem_closedBall_self pr.le)).hasDerivAt.sub_const (L x)).const_mul
      Complex.I).cexp)
    simpa only [sub_self,mul_zero,Complex.exp_zero,one_mul] using d
  have cl : DifferentiableOn ℂ G (closure (ball x R)) := fun z hz =>
    (dg z (closure_ball_subset_closedBall hz)).differentiableWithinAt
  have b : ∀ z ∈ sphere x R, ‖G z‖ ≤ Real.exp (2*B) := by
    intro z hz
    unfold G
    rw [Complex.norm_exp,Real.exp_le_exp,Complex.mul_re,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,Complex.sub_im]
    linarith only [(abs_le.mp (bd x (mem_closedBall_self pr.le))).2,
      (abs_le.mp (bd z (sphere_subset_closedBall hz))).1]
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr cl.diffContOnCl b
  rwa [der.deriv,norm_mul,Complex.norm_I,one_mul] at h

theorem disc_ratio {U S : Set ℂ} {x y : ℂ} {R : ℝ}
    (op : IsOpen U) (cv : Convex ℝ U) (seg : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S)
    (pr : 0 < R) (tube : ∀ z ∈ S, closedBall z R ⊆ U)
    {F : ℝ → ℂ → ℂ} {d : ℕ}
    (ct : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (Icc 0 1 ×ˢ U))
    (nz : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ U, F t z ≠ 0) (one : ∀ z ∈ U, F 0 z = 1)
    (pol : ∀ z ∈ U, ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ t ∈ Icc (0:ℝ) 1, F t z = p.eval (t:ℂ))
    (an : ∀ z ∈ U, DifferentiableAt ℂ (F 1) z) :
    ‖F 1 y‖ ≤ ‖F 1 x‖ * Real.exp ((Real.exp (2*((d+1:ℝ)*π)) / R) * ‖y-x‖) := by
  have sub : S ⊆ U := fun z hz => tube z hz (mem_closedBall_self pr.le)
  obtain ⟨L,h⟩ := disc_log op cv ⟨x,sub hx⟩ ct nz one pol an
  have bd (z) (hz : z ∈ S) := log_speed (L := L) pr
    (fun w hw => (h w (tube z hz hw)).1) (fun w hw => (h w (tube z hz hw)).2.2)
  have diff := seg.norm_image_sub_le_of_norm_deriv_le (f := L)
    (fun z hz => (h z (sub hz)).1) bd hx hy
  rw [← (h y (sub hy)).2.1,← (h x (sub hx)).2.1,Complex.norm_exp,Complex.norm_exp,
    ← Real.exp_add,Real.exp_le_exp]
  have cmp := (Complex.re_le_norm _).trans diff
  rw [Complex.sub_re] at cmp
  linarith only [cmp]

end Matheron.Boundary
