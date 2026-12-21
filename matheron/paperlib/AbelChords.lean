import LaplaceProfiles

/-! Approach the imaginary axis along horizontal rays. The cancellation
inside each hinge must be retained for infinite curvature measures. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Matheron.Contact.CurvatureProfile

variable {z : ℂ}

private theorem kernel_bound (hr : 0 ≤ z.re) (small : ‖z‖ ≤ 2) {s : ℝ} (ps : 0 ≤ s) :
    ‖1 - Complex.exp (-(s:ℂ)*z)‖ ≤ 4 * min 1 s := by
  rcases le_total s (1/2) with le | le
  · have b : ‖-(s:ℂ)*z‖ ≤ s*2 := by
      rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ps]
      exact mul_le_mul_of_nonneg_left small ps
    rw [min_eq_right (by linarith : s ≤ 1),norm_sub_rev]
    exact (Complex.norm_exp_sub_one_le (b.trans (by linarith))).trans (by linarith)
  · have e : ‖Complex.exp (-(s:ℂ)*z)‖ ≤ 1 := by
      rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,Complex.neg_re,
        Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ps) hr
    have low : 1/2 ≤ min 1 s := le_min (by norm_num) le
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

theorem abel (P : CurvatureProfile) [SFinite P.κ] (hr : 0 ≤ z.re) (unit : ‖z‖ ≤ 1) :
    Tendsto (fun ε : ℝ => normalizedLaplace P.height (z+ε)) (𝓝[>] 0) (𝓝 (P.transform z)) := by
  have move : Tendsto (fun ε : ℝ => z+ε) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous (fun ε : ℝ => z+ε) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have bound : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (z+ε).re ∧ ‖z+ε‖ ≤ 2 := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ε pe le
    have p : 0 < ε := pe
    have e : ε < 1 := le
    exact ⟨by rw [Complex.add_re,Complex.ofReal_re]; linarith,
      (norm_add_le _ _).trans (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]; linarith)⟩
  let F (ε s : ℝ) := 1 - Complex.exp (-(s:ℂ)*(z+ε))
  have lim : Tendsto (fun ε => ∫ s, F ε s ∂P.κ) (𝓝[>] 0)
      (𝓝 (∫ s : ℝ, 1 - Complex.exp (-(s:ℂ)*z) ∂P.κ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s : ℝ => 4 * min 1 s)
    · exact Eventually.of_forall fun ε => (show Continuous (F ε) by unfold F; fun_prop).aestronglyMeasurable
    · exact bound.mono fun ε h => P.support.mono fun _ ps => kernel_bound h.1.le h.2 ps
    · exact P.moment.const_mul 4
    · exact Eventually.of_forall fun s =>
        tendsto_const_nhds.sub (Complex.continuous_exp.continuousAt.tendsto.comp
          (move.const_mul (-(s:ℂ))))
  exact (((move.mul_const (P.m:ℂ)).add_const (P.b:ℂ)).add lim).congr'
    (bound.mono fun _ h => (P.laplace_eq h.1).2.symm)

end Matheron.Contact.CurvatureProfile
