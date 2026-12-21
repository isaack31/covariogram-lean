import JumpSeries

/-! Quadratic decay from relative drift. Positivity turns the square
of a jump into its real part. We compare successive weights only at
the smaller frequency. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

namespace Orbit
variable {ι : Type*} {a : ℝ} (o : Orbit ι a)

private theorem difference (n : ℕ) {t : ℝ} (ht : 0 < t) :
    t * ‖wave (o.w n) o.u (o.x (n+1)) - wave (o.w (n+1)) o.u (o.x (n+1))‖ ≤
      o.M * |o.x n| * (t ^ 2 * (∑' i, o.w (n+1) i) + 2 * o.G (n+1)) := by
  have hm := mul_nonneg o.slope (abs_nonneg (o.x n))
  have s := (o.terms (n+1) (o.x (n+1))).hasSum
  have f := (((o.terms n (o.x (n+1))).hasSum.sub s).mul_left (t : ℂ))
  have g := ((((o.weights (n+1)).hasSum.mul_left (t ^ 2)).add
    ((Complex.hasSum_re s).mul_left 2)).mul_left (o.M * |o.x n|))
  have est := f.norm_le_of_bounded g (by
    intro i
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (o.drift n i) (norm_nonneg _)) ht.le).trans
    have k (x : ℝ) : t * ‖kernel x‖ ≤ t ^ 2 + 2 * (kernel x).re := by
      nlinarith [norm_kernel_sq x, sq_nonneg (t - ‖kernel x‖)]
    linarith only [mul_le_mul_of_nonneg_left (k (o.x (n+1) * o.u i))
      (mul_nonneg hm (o.weight (n+1) i))])
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at est
  exact est.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))) hm)

private theorem sqrt_step (n : ℕ) (h : 0 < o.G (n+1))
    (eq : o.G n = ‖wave (o.w n) o.u (o.x (n+1))‖) :
    √(o.G n) ≤ √(o.G (n+1)) + o.M * ((∑' i, 4 * o.μ i) + 2) * |o.x n| := by
  have hz := Real.sqrt_pos.mpr h
  have d := o.difference n hz
  have m := (o.weights (n+1)).tsum_le_tsum (o.bound (n+1)) (o.mass.mul_left 4)
  have p := mul_nonneg o.slope (abs_nonneg (o.x n))
  have b := d.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left m (sq_nonneg _)) le_rfl) p)
  let c := o.M * ((∑' i, 4 * o.μ i) + 2) * |o.x n|
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg o.slope (add_nonneg
    (tsum_nonneg fun i => mul_nonneg (by norm_num) (o.nonneg i)) (by norm_num))) (abs_nonneg _)
  have hs : o.G n - o.G (n+1) ≤ √(o.G (n+1)) * c := by
    apply le_of_mul_le_mul_left _ hz
    rw [eq, ← mul_assoc, ← sq, Real.sq_sqrt h.le]
    rw [Real.sq_sqrt h.le] at b
    unfold c
    have tri : ‖wave (o.w n) o.u (o.x (n+1))‖ - o.G (n+1) ≤
        ‖wave (o.w n) o.u (o.x (n+1)) - wave (o.w (n+1)) o.u (o.x (n+1))‖ :=
      norm_sub_norm_le _ _
    linarith only [b, mul_le_mul_of_nonneg_left tri hz.le]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg hz.le hc, ?_⟩
  change o.G n ≤ (√(o.G (n+1)) + c) ^ 2
  nlinarith [Real.sq_sqrt h.le, mul_nonneg hz.le hc]

theorem quadratic (pos : ∀ n, 0 < o.G n)
    (eq : ∀ n, o.G n = ‖wave (o.w n) o.u (a * o.x n)‖) :
    ∃ B, ∀ n, o.G n ≤ o.x n ^ 2 * B := by
  let C := o.M * ((∑' i, 4 * o.μ i) + 2)
  let D := C / (1 - a)
  have dc : D * (1 - a) = C := div_mul_cancel₀ _ (sub_pos.mpr o.small).ne'
  let r (n : ℕ) := √(o.G n) - D * |o.x n|
  have inc : Monotone r := by
    apply monotone_nat_of_le_succ
    intro n
    have b := o.sqrt_step n (pos _) (by rw [o.step, eq])
    change √(o.G n) ≤ √(o.G (n+1)) + C * |o.x n| at b
    dsimp only [r]
    rw [o.step, abs_mul, abs_of_pos o.pos]
    linarith only [b, congrArg (· * |o.x n|) dc]
  have lim : Tendsto r atTop (𝓝 0) := by
    simpa [r] using o.decay.sqrt.sub (o.zero.abs.const_mul D)
  refine ⟨D ^ 2, fun n => ?_⟩
  have h : r n ≤ 0 := ge_of_tendsto lim (eventually_ge_atTop n |>.mono fun _ hn => inc hn)
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sub_nonpos.mp h) 2
  rwa [Real.sq_sqrt (pos n).le, mul_pow, sq_abs, mul_comm] at b

end Orbit

end Matheron.Contact.Jumps
