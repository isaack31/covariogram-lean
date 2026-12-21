import JumpDecay
import JumpMoment

/-! The two frequencies have the same drift. Subtract the linear
part atom by atom and take a single quadratic limit at each scale. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

namespace Orbit
variable {ι : Type*} {a : ℝ} (o : Orbit ι a)

private def term (b : ℝ) (n : ℕ) (i : ι) : ℂ :=
  (o.w n i : ℂ) * quad (o.x n) (b * o.u i)

private def Q (b : ℝ) (n : ℕ) : ℂ := ∑' i, o.term b n i

private theorem majorant (b : ℝ) (n : ℕ) (i : ι) :
    ‖o.term b n i‖ ≤ (12 * b ^ 2) * o.moment i := by
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (o.weight n i)]
  refine (mul_le_mul (o.bound n i) (quad_bound _ _) (norm_nonneg _)
    ((o.weight n i).trans (o.bound n i))).trans ?_
  unfold moment
  exact le_of_eq (by ring)

private theorem summed (h : Summable o.moment) (b : ℝ) (n : ℕ) :
    HasSum (o.term b n) (o.Q b n) :=
  (Summable.of_norm_bounded (h.mul_left _) (o.majorant b n)).hasSum

private theorem limit_Q (h : Summable o.moment) (b : ℝ) :
    Tendsto (o.Q b) atTop (𝓝 (Complex.ofReal (b ^ 2 * (∑' i, o.moment i) / 2) : ℂ)) := by
  have E : Complex.ofReal (b ^ 2 * (∑' i, o.moment i) / 2) =
      ∑' i, (o.μ i : ℂ) * (↑(b * o.u i) ^ 2 * (1 / 2)) := by
    rw [mul_div_right_comm, ← tsum_mul_left, Complex.ofReal_tsum]
    refine tsum_congr fun i => ?_
    unfold moment
    push_cast
    ring
  rw [E]
  exact tendsto_tsum_of_dominated_convergence (f := o.term b) (h.mul_left _)
    (fun i => (o.limit i).ofReal.mul (quad_limit o.zero _))
    (Eventually.of_forall (o.majorant b))

private theorem compare_Q (h : Summable o.moment) (n : ℕ)
    (eq : o.G n = ‖wave (o.w n) o.u (a * o.x n)‖) :
    (1 - a) * (o.Q 1 n).re ≤ ‖o.Q a n - a * o.Q 1 n‖ := by
  let d := o.x n
  let F := wave (o.w n) o.u
  have e : d ^ 2 * (o.Q 1 n).re = (F d).re := by
    apply ((Complex.hasSum_re (o.summed h 1 n)).mul_left (d ^ 2)).unique
    apply (Complex.hasSum_re (o.terms n d).hasSum).congr_fun
    intro i
    simp only [term, one_mul, scale_re, d]
  have sub : (d : ℂ) ^ 2 * (o.Q a n - a * o.Q 1 n) = F (a * d) - a * F d := by
    apply (((o.summed h a n).sub ((o.summed h 1 n).mul_left (a : ℂ))).mul_left _).unique
    apply ((o.terms n (a*d)).hasSum.sub ((o.terms n d).hasSum.mul_left (a : ℂ))).congr_fun
    intro i
    simp only [term, one_mul]
    change (d : ℂ) ^ 2 * (↑(o.w n i) * quad d (a * o.u i) -
      a * (↑(o.w n i) * quad d (o.u i))) = _
    rw [mul_sub, mul_left_comm _ (o.w n i : ℂ), scale_quad, mul_left_comm _ (a : ℂ),
      mul_left_comm ((d : ℂ) ^ 2) (o.w n i : ℂ), scale_quad,
      show d * (a * o.u i) = a * d * o.u i by ring]
    push_cast
    ring
  have t := norm_sub_norm_le (F (a*d)) (a * F d)
  change ‖F d‖ = ‖F (a * d)‖ at eq
  rw [← eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos o.pos,
    ← sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at t
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (show d ≠ 0 from o.ne n))
  rw [mul_left_comm, e]
  linarith only [t, mul_le_mul_of_nonneg_left (Complex.re_le_norm (F d))
    (sub_nonneg.mpr o.small.le)]

/-- A nonzero geometric orbit cannot carry equal moduli at both scales.
This includes infinitely many jumps at unbounded locations. -/
theorem obstruction (pos : ∀ n, 0 < o.G n)
    (eq : ∀ n, o.G n = ‖wave (o.w n) o.u (a * o.x n)‖) : False := by
  obtain ⟨_,bound⟩ := o.quadratic pos eq
  have h := o.finite_moment bound
  let m := ∑' i, o.moment i
  have hm : 0 < m := o.moment_pos h
  have t := o.limit_Q h 1
  simp only [one_pow, one_mul] at t
  have b := le_of_tendsto_of_tendsto
    (((Complex.continuous_re.tendsto _).comp t).const_mul (1 - a))
    ((o.limit_Q h a).sub (t.const_mul (a : ℂ))).norm
    (Eventually.of_forall fun n => o.compare_Q h n (eq n))
  rw [Complex.ofReal_re, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at b
  change (1 - a) * (m / 2) ≤ |a ^ 2 * m / 2 - a * (m / 2)| at b
  have hp := sub_pos.mpr o.small
  have hi := mul_pos (mul_pos o.pos hp) hm
  rw [abs_of_nonpos (by linarith only [hi] : a ^ 2 * m / 2 - a * (m / 2) ≤ 0)] at b
  linarith only [b, mul_pos (pow_pos hp 2) hm]

end Orbit

end Matheron.Contact.Jumps
