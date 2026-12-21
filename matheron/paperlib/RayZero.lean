import HadamardSplit
import LogEnvelope

/-! A normalized contact factor of order at most one has a zero
as soon as its modulus increases somewhere on both real half-axes. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Liu

variable {f : ℂ → ℂ}

theorem Ray.zero_of_rise (hf : Ray f)
    (pos : ∃ t : ℝ, 0 < t ∧ 1 < ‖f t‖)
    (neg : ∃ t : ℝ, 0 < t ∧ 1 < ‖f (-(t:ℂ))‖) :
    ∃ z, f z = 0 := by
  by_contra! h
  have none (a : ℂ) : mult f a = 0 := by
    rw [hf.mult_eq,analyticOrderAt_eq_zero.mpr (Or.inr (h a))]
    rfl
  have pure (z : ℂ) : ‖f z‖ = Real.exp (deriv f 0 * z).re := by
    rw [hf.reconstruct]
    simp [canonical,none,Complex.norm_exp]
  obtain ⟨r,hr,rise⟩ := pos
  obtain ⟨s,hs,fall⟩ := neg
  rw [pure,Real.one_lt_exp_iff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] at rise
  rw [pure,Real.one_lt_exp_iff,mul_neg,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] at fall
  exact (not_lt_of_ge (mul_nonneg (pos_of_mul_pos_left rise hr.le).le hs.le)) (neg_pos.mp fall)

private theorem rise_of_mean (s : Scales) (g : ℝ → ℂ)
    (h : 0 < s.avg (fun t => cutLog t (g t))) :
    ∃ t : ℝ, 0 < t ∧ 1 < ‖g t‖ := by
  by_contra! small
  apply h.not_ge
  calc
    _ ≤ s.avg (fun _ => (0:ℝ)) := by
      apply Scales.mono
      intro i _
      unfold cutLog
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (s.pos i).le)
        (Real.log_nonpos (le_max_of_le_left (norm_nonneg _))
          (max_le (small _ (s.pos i)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))))
    _ = _ := s.const _

theorem Ray.zero_of_means (hf : Ray f) {p m : Scales}
    (plus : 0 < p.avg (fun t => cutLog t (f t)))
    (minus : 0 < m.avg (fun t => cutLog t (f (-(t:ℂ))))) :
    ∃ z, f z = 0 :=
  hf.zero_of_rise (rise_of_mean p (fun t => f t) plus)
    (rise_of_mean m (fun t => f (-(t:ℂ))) minus)

end Matheron.Liu
