import HalfBands

/-! The real part after multiplication by i is a sum of nonnegative
band integrals. Once they vanish, the complex integral remembers only
the interval of minima. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

open MeasureTheory Set Real

namespace Half
variable {ψ : ℝ → ℝ} (s : Half ψ)

theorem re_mono (m : Measurable ψ) : Monotone fun n => (s.cut 1 0 n).re := by
  apply monotone_nat_of_le_succ
  intro n
  rw [s.re_step m]
  exact le_add_of_nonneg_right (s.sine_nonneg n)

theorem re_nn (m : Measurable ψ) (n : ℕ) : 0 ≤ (s.cut 1 0 n).re := by
  have h := s.re_mono m (Nat.zero_le n)
  simpa [s.initial] using h

private theorem grid_phase (x : ℝ) (n : ℕ) :
    phase Complex.I 0 x (grid n) = 1 := by
  rw [phase, zero_mul, zero_sub, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
  have h : Complex.I * (grid n : ℂ) = n * (2 * (π : ℂ) * Complex.I) := by
    unfold grid
    push_cast
    ring
  rw [h, Complex.exp_nat_mul_two_pi_mul_I, inv_one]

theorem constant_cut (m : Measurable ψ) (hz : ∀ n, s.sine n = 0) (n : ℕ) :
    s.cut 1 0 n = (s.D 0 : ℂ) * Complex.I := by
  induction n with
  | zero => exact s.initial
  | succ n ih =>
    rw [s.increment m, ih]
    have eq := affine_band Complex.I (q := 0) (ψ := fun u => ψ (s.σ * u))
      (sub_nonneg.mpr (grid_mono (Nat.lt_succ_self n)).le)
      (s.slope_nn n) (s.step n) (by simp) (by
        intro p v hv
        rw [grid_step, add_sub_cancel_left] at hv
        exact s.value (hz n) p v hv)
    rw [show grid n + (grid (n+1) - grid n) = grid (n+1) by ring,
      grid_phase, grid_phase, sub_self, mul_zero] at eq
    simp only [integrand, Complex.ofReal_one, one_mul, zero_mul, eq.2, add_zero]

theorem vanishing (s t : Half ψ) (m : Measurable ψ)
    (h : Tendsto (fun n => ‖s.cut 1 0 n + t.cut 1 0 n‖) atTop (𝓝 0)) :
    (∀ n, s.sine n = 0 ∧ t.sine n = 0) ∧ s.D 0 = 0 ∧ t.D 0 = 0 := by
  have bound (n : ℕ) : (s.cut 1 0 n).re + (t.cut 1 0 n).re ≤ 0 := by
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    refine (add_le_add (s.re_mono m hk) (t.re_mono m hk)).trans ?_
    rw [← Complex.add_re]
    exact Complex.re_le_norm _
  have both (n : ℕ) : s.sine n = 0 ∧ t.sine n = 0 := by
    have e := bound (n+1)
    rw [s.re_step m, t.re_step m] at e
    constructor <;> linarith only [e,s.re_nn m n,t.re_nn m n,s.sine_nonneg n,t.sine_nonneg n]
  refine ⟨both,?_⟩
  have z : ((s.D 0 : ℂ) * Complex.I + (t.D 0 : ℂ) * Complex.I) = 0 := by
    apply norm_eq_zero.mp
    simp only [s.constant_cut m (fun n => (both n).1), t.constant_cut m (fun n => (both n).2)] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  have e := congrArg Complex.im z
  simp at e
  constructor <;> linarith [s.base,t.base]

end Half

end Matheron.Contact.Jumps
