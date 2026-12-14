import Localization
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

open MeasureTheory Set Metric Filter
open scoped FourierTransform RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L C : Set E}

/-! Analytic continuation from real frequencies for compact inverses.
The complex line is parametrized so that z = I gives the tilt x. -/

variable {α β : E → E → ℂ}

/-- The line through the point with frequency ξ and real tilt w. -/
def EntireLines (α : E → E → ℂ) : Prop :=
  ∀ ξ x w : E, Differentiable ℂ (fun z : ℂ =>
    α (ξ + (z.re / (2 * Real.pi)) • x) (z.im • x + w))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem EntireLines.reverse (h : EntireLines β) : EntireLines (reverseFactor β) := by
  intro ξ x w
  simpa only [reverseFactor, neg_add, smul_neg] using h (-ξ) (-x) (-w)

private def phase (ξ x u : E) (z : ℂ) :=
  (-Complex.I * (⟪u,x⟫ : ℂ)) * z + (↑(-2 * Real.pi * ⟪u,ξ⟫) * Complex.I)

private def lineIntegral (C : Set E) (f : E → ℝ) (ξ x : E) (z : ℂ) :=
  ∫ u in C, (f u : ℂ) * Complex.exp (phase ξ x u z)

private theorem analytic_lineIntegral (hC : Body C) {f : E → ℝ}
    (hf : MemLp f 2 (volume.restrict C)) (ξ x : E) :
    Differentiable ℂ (lineIntegral C f ξ x) := by
  let _ : IsFiniteMeasure (volume.restrict C) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hC.compact.measure_lt_top⟩
  have int : IntegrableOn (fun u => (f u : ℂ)) C volume :=
    hf.ofReal.integrable (by norm_num)
  let J := fun (z : ℂ) (u : E) => Complex.exp (phase ξ x u z) * (-Complex.I * (⟪u,x⟫ : ℂ))
  let G := fun (z : ℂ) (u : E) => (f u : ℂ) * Complex.exp (phase ξ x u z)
  let D := fun (z : ℂ) (u : E) => (f u : ℂ) * J z u
  have ig (z) : IntegrableOn (G z) C volume :=
    int.mul_continuousOn (by unfold phase; fun_prop) hC.compact
  intro z₀
  obtain ⟨R, bound⟩ := ((isCompact_closedBall z₀ 1).prod hC.compact).exists_bound_of_continuousOn
    (f := fun p : ℂ × E => J p.1 p.2) (by unfold J phase; fun_prop)
  have ider : IntegrableOn (D z₀) C volume :=
    int.mul_continuousOn (by unfold J phase; fun_prop) hC.compact
  have bd : ∀ᵐ u ∂(volume.restrict C), ∀ z ∈ closedBall z₀ 1, ‖D z u‖ ≤ ‖(f u : ℂ)‖ * R := by
    filter_upwards [ae_restrict_mem hC.compact.measurableSet] with u hu z hz
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (bound (z,u) ⟨hz,hu⟩) (norm_nonneg _))
  have der : ∀ᵐ u ∂(volume.restrict C), ∀ z ∈ closedBall z₀ 1,
      HasDerivAt (fun y => G y u) (D z u) z := by
    filter_upwards with u z _
    have d := (((hasDerivAt_id' z).const_mul (-Complex.I * (⟪u,x⟫ : ℂ))).add_const
      (↑(-2 * Real.pi * ⟪u,ξ⟫) * Complex.I)).cexp.const_mul (f u : ℂ)
    simpa only [mul_one] using! d
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := D)
    (closedBall_mem_nhds z₀ zero_lt_one) (Eventually.of_forall fun z => (ig z).1)
    (ig z₀) ider.1 bd (int.norm.mul_const R) der).2.differentiableAt

private theorem lineIntegral_eq (hC : Body C) (f : E → ℝ) (ξ x : E) (z : ℂ) :
    lineIntegral C f ξ x z =
    𝓕 (tilted C f (z.im • x)) (ξ + (z.re / (2 * Real.pi)) • x) := by
  rw [Real.fourier_eq', lineIntegral, ← integral_indicator hC.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ C
  · rw [indicator_of_mem hu, tilted, indicator_of_mem hu, smul_eq_mul, Tilt,
      Complex.ofReal_mul (Real.exp _) _, Complex.ofReal_exp, real_inner_smul_left,
      real_inner_comm u x, inner_add_right, real_inner_smul_right]
    rw [← mul_assoc, ← Complex.exp_add, mul_comm (f u : ℂ)]
    congr 2
    unfold phase
    conv_lhs => arg 1; arg 2; rw [← Complex.re_add_im z]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  · simp [tilted, hu]

/-- Values at real frequencies determine every tilted Fourier identity.
The only geometric input at this step is a common compact container. -/
theorem extend_frequency (hC : Body C) {f : E → ℝ} (hf : MemLp f 2 (volume.restrict C))
    (ha : EntireLines α) (hb : EntireLines β) (w : E)
    (real : ∀ ξ, 𝓕 (tilted C f 0) ξ = α ξ w * β ξ (-w)) (x ξ : E) :
    𝓕 (tilted C f x) ξ = α ξ (x + w) * β ξ (x - w) := by
  have hd := (ha ξ x w).mul (hb ξ x (-w))
  have h1 := Complex.analyticOnNhd_univ_iff_differentiable.mpr (analytic_lineIntegral hC hf ξ x)
  have h2 := Complex.analyticOnNhd_univ_iff_differentiable.mpr hd
  have tend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt, ?_⟩
    exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht => Complex.ofReal_ne_zero.mpr ht)
  have cont := h1.eq_of_frequently_eq h2 (tend.frequently (Eventually.of_forall (fun t => by
    simp only [Pi.mul_apply, lineIntegral_eq hC, Complex.ofReal_im, zero_smul, zero_add]
    apply real)).frequently)
  simpa [lineIntegral_eq hC, sub_eq_add_neg] using congrFun cont Complex.I

end Matheron
