import PWBound

open MeasureTheory Set Metric Filter
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {F : (E →L[ℝ] ℂ) → ℂ} {M R d t : ℝ}

theorem moved_integral (hf : AnalyticOnNhd ℂ F univ)
    (m : 0 ≤ M) (r : 0 ≤ R) (b : ∀ v, ‖F v‖ ≤ M * Real.exp (R * ‖v‖))
    (hd : (Module.finrank ℝ E : ℝ) < d) (ht : 0 < t) (x : E) (z : ℂ) :
    (∫ ξ, moved F t x ξ z) = 𝓕⁻ (damp (fun ξ => coords F ξ 0) t) x := by
  have real (s : ℝ) :
      (∫ ξ, moved F t x ξ s) = 𝓕⁻ (damp (fun ξ => coords F ξ 0) t) x := by
    rw [Real.fourierInv_eq']
    simp_rw [moved_real]
    exact integral_add_right_eq_self (fun ξ => Complex.exp (↑(2*Real.pi*⟪ξ,x⟫) * Complex.I) •
      damp (fun u => coords F u 0) t ξ) (s • x)
  have zero := real 0
  rw [Complex.ofReal_zero] at zero
  refine Eq.trans (integral_const_of_translate _ (moved_continuous hf t x)
    (moved_differentiable hf t x) ?_ (fun s => (real s).trans zero.symm) z) zero
  intro T
  have cont : Continuous (fun w : ℂ => M * Real.exp (budget (price E R) d t ‖x‖ w)) := by
    unfold budget
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) T).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨_,(exp_weight_integrable hd).const_mul B, fun ξ w hw => ?_⟩
  apply (moved_bound m r b d ht x ξ w).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (le_abs_self _).trans (hB w (by simpa using hw))

theorem damp_integrable (hf : AnalyticOnNhd ℂ F univ)
    (m : 0 ≤ M) (r : 0 ≤ R) (b : ∀ v, ‖F v‖ ≤ M * Real.exp (R * ‖v‖))
    (hd : (Module.finrank ℝ E : ℝ) < d) (ht : 0 < t) :
    Integrable (damp (fun ξ => coords F ξ 0) t) := by
  have c := continuousOn_univ.mp hf.continuousOn
  refine ((exp_weight_integrable hd).const_mul
    (M * Real.exp (budget (price E R) d t ‖(0:E)‖ 0))).mono'
    (show Continuous (damp (fun ξ => coords F ξ 0) t) by unfold damp coords point; fun_prop).aestronglyMeasurable
      (.of_forall fun ξ => ?_)
  have k := moved_bound m r b d ht (0 : E) ξ ((0 : ℝ) : ℂ)
  rw [moved_real] at k
  simpa using k

theorem inverse_damp_far (hf : AnalyticOnNhd ℂ F univ)
    (m : 0 ≤ M) (r : 0 ≤ R) (b : ∀ v, ‖F v‖ ≤ M * Real.exp (R * ‖v‖))
    (hd : (Module.finrank ℝ E : ℝ) < d) (x : E) (hx : price E R + d + 1 ≤ ‖x‖) :
    Tendsto (fun u => 𝓕⁻ (damp (fun ξ => coords F ξ 0) u) x) atTop (𝓝 0) := by
  have a : 0 ≤ price E R := by unfold price; positivity
  have p := (Nat.cast_nonneg _).trans hd.le
  let I := ∫ ξ : E, Real.exp (-d * ‖ξ‖)
  have decay : Tendsto (fun u : ℝ => M * Real.exp (-u) * I) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul M).mul_const I
  refine squeeze_zero_norm' ?_ decay
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [← moved_integral hf m r b hd hu x (↑u * Complex.I)]
  change _ ≤ M * Real.exp (-u) * ∫ ξ : E, Real.exp (-d * ‖ξ‖)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((exp_weight_integrable hd).const_mul _)
  filter_upwards with ξ
  exact (moved_bound m r b d hu x ξ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (budget_far a p hu hx)) m) (Real.exp_pos _).le)

end Matheron.Liu
