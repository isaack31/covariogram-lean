import RationalEnds

/-! A common multiplier, possibly unbounded, drops out of the
comparison between a polynomial and its reflection on the real axis. -/
open Filter Polynomial
open scoped Topology
noncomputable section
namespace Matheron.Boundary

private theorem reverse_norm (P : ℂ[X]) (t : ℂ) (ht : t ≠ 0) :
    ‖P.reverse.eval t⁻¹‖ * ‖t‖ ^ P.natDegree = ‖P.eval t‖ := by
  let : Invertible t := invertibleOfNonzero ht
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) t P
  simp only [invOf_eq_inv,eval₂_id] at h
  rw [← norm_pow,← norm_mul,h]

theorem equal_modulus_limits {a b : ℝ} {F G H : ℝ → ℝ} (P : ℂ[X])
    (l : Tendsto F atTop (𝓝 a)) (r : Tendsto G atTop (𝓝 b))
    (p : ∀ t, F t = H t * ‖P.eval (t:ℂ)‖)
    (q : ∀ t, G t = H t * ‖P.eval (-(t:ℂ))‖) : a = b := by
  by_cases zero : P = 0
  · exact tendsto_nhds_unique_of_eventuallyEq l r
      (Eventually.of_forall fun t => by simp [p,q,zero])
  have nz : P.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr zero
  have h : Tendsto (fun t : ℝ => (t:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have g : Tendsto (fun t : ℝ => (-(t:ℂ))⁻¹) atTop (𝓝 0) := by
    simpa only [inv_neg,neg_zero] using h.neg
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr nz)
  refine tendsto_nhds_unique_of_eventuallyEq
    (l.mul (P.reverse.continuousAt.tendsto.comp g).norm)
    (r.mul (P.reverse.continuousAt.tendsto.comp h).norm) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have nt := Complex.ofReal_ne_zero.mpr ht.ne'
  change F t * ‖P.reverse.eval (-(t:ℂ))⁻¹‖ = G t * ‖P.reverse.eval (t:ℂ)⁻¹‖
  rw [p,q,← reverse_norm P _ nt,← reverse_norm P _ (neg_ne_zero.mpr nt),norm_neg]
  ring

end Matheron.Boundary
