import JumpSeries

/-! A quadratic bound forces a finite, strictly positive second moment.
We pass to the limit first on every finite set of atoms. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

namespace Orbit
variable {ι : Type*} {a : ℝ} (o : Orbit ι a)

def moment (i : ι) : ℝ := o.μ i * o.u i ^ 2

theorem moment_nonneg (i : ι) : 0 ≤ o.moment i :=
  mul_nonneg (o.nonneg i) (sq_nonneg _)

theorem moment_pos (h : Summable o.moment) : 0 < ∑' i, o.moment i := by
  obtain ⟨i,hi,hu⟩ := o.atom
  exact h.tsum_pos o.moment_nonneg i (mul_pos hi (sq_pos_of_ne_zero hu))

theorem scale_re (d v w : ℝ) :
    d ^ 2 * ((w : ℂ) * quad d v).re = ((w : ℂ) * kernel (d * v)).re := by
  have e := congrArg Complex.re (scale_quad d v)
  rw [← Complex.ofReal_pow] at e
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_re, Complex.I_re, mul_zero, add_zero] at e ⊢
  rw [mul_left_comm, e]

theorem finite_moment {B : ℝ} (h : ∀ n, o.G n ≤ o.x n ^ 2 * B) :
    Summable o.moment := by
  apply summable_of_sum_le o.moment_nonneg (c := 2 * B)
  intro S
  have lim (i : ι) : Tendsto (fun n => ((o.w n i : ℂ) * quad (o.x n) (o.u i)).re)
      atTop (𝓝 (o.moment i / 2)) := by
    have e := (Complex.continuous_re.tendsto _).comp
      ((o.limit i).ofReal.mul (quad_limit o.zero (o.u i)))
    have id : ((o.μ i : ℂ) * ((o.u i : ℂ) ^ 2 * (1 / 2))).re = o.moment i / 2 := by
      suffices h : (o.μ i : ℂ) * ((o.u i : ℂ) ^ 2 * (1 / 2)) =
          ↑(o.moment i / 2) by rw [h, Complex.ofReal_re]
      unfold moment
      push_cast
      ring
    rw [← id]
    exact e
  have b : ∑ i ∈ S, o.moment i / 2 ≤ B := by
    refine le_of_tendsto (tendsto_finsetSum S (fun i _ => lim i)) (Eventually.of_forall fun n => ?_)
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (o.ne n))
    rw [Finset.mul_sum]
    simp_rw [scale_re]
    have s := Complex.hasSum_re (o.terms n (o.x n)).hasSum
    refine ((s.summable.sum_le_tsum S ?_).trans s.tsum_eq.le).trans
      ((Complex.re_le_norm _).trans (h n))
    intro i _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (o.weight n i) (re_kernel_nonneg _)
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at b
  linarith

end Orbit

end Matheron.Contact.Jumps
