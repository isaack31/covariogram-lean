import Gluing

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ


/-! Coordinate change to the Fourier convention of mathlib.
The real tilt gives a real exponential, and the frequency has sign −. -/

def axis : E →L[ℝ] (E →L[ℝ] ℂ) :=
  ((ContinuousLinearMap.compL ℝ E ℝ ℂ) Complex.ofRealCLM).comp (innerSL ℝ)

def point (ξ x : E) : V :=
  axis x + (-2 * (Real.pi : ℂ) * Complex.I) • axis ξ

theorem point_apply (ξ x u : E) :
    point ξ x u = (⟪x,u⟫:ℂ) + (-2 * (Real.pi:ℂ) * Complex.I) * (⟪ξ,u⟫:ℂ) := rfl

theorem point_reflect (ξ x : E) : point (-ξ) (-x) = -point ξ x := by
  simp only [point, map_neg, smul_neg]
  abel

theorem point_bar (ξ x : E) : point (-ξ) x = bar (point ξ x) := by
  apply ContinuousLinearMap.ext
  intro u
  simp [point_apply, bar_apply, inner_neg_left, map_ofNat]

theorem point_zero (x : E) : point 0 x = axis x := by
  apply ContinuousLinearMap.ext
  intro u
  change point 0 x u = (⟪x,u⟫:ℂ)
  simp [point_apply]

theorem point_add (ξ x w : E) : point ξ x + axis w = point ξ (x+w) := by
  rw [point, point, map_add, add_right_comm]

theorem point_sub (ξ x w : E) : point ξ x - axis w = point ξ (x-w) := by
  simpa only [sub_eq_add_neg, map_neg] using point_add ξ x (-w)

private theorem point_line (ξ x w : E) (z : ℂ) :
    point (ξ + (z.re / (2 * Real.pi)) • x) (z.im • x + w) =
      point ξ w + (-Complex.I * z) • axis x := by
  apply ContinuousLinearMap.ext
  intro u
  change point _ _ u = point ξ w u + (-Complex.I * z) * (⟪x,u⟫:ℂ)
  rw [point_apply, point_apply, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  push_cast
  conv_rhs => arg 2; arg 1; arg 2; rw [← Complex.re_add_im z]
  field_simp [Real.pi_ne_zero]
  ring_nf
  simp [Complex.I_sq]

def coords (F : V → ℂ) (ξ x : E) := F (point ξ x)

variable {F : (E →L[ℝ] ℂ) → ℂ}

theorem coords_entire (hf : AnalyticOnNhd ℂ F univ) : EntireLines (coords F) := by
  intro ξ x w
  unfold coords
  simp_rw [point_line]
  have line : Differentiable ℂ (fun z : ℂ => point ξ w + (-Complex.I * z) • axis x) := by
    fun_prop
  exact (show Differentiable ℂ F from fun v => (hf v (mem_univ _)).differentiableAt).comp line

theorem coords_smooth (hf : AnalyticOnNhd ℂ F univ) :
    ContDiff ℝ 1 (fun x => (coords F 0 x).re) := by
  unfold coords
  simp_rw [point_zero]
  exact Complex.reCLM.contDiff.comp
    (((hf.contDiff (n := 1)).restrict_scalars ℝ).comp axis.contDiff)

theorem coords_hermitian (herm : ∀ v, F (bar v) = conj (F v)) : Hermitian (coords F) := by
  intro ξ x
  rw [coords, point_bar, herm]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

theorem transform_point (hK : Body K) (ξ x : E) :
    𝓕 (tilted K (fun _ => 1) x) ξ = exponentialTransform K (point ξ x) := by
  rw [Real.fourier_eq', exponentialTransform, ← integral_indicator hK.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ K
  · rw [indicator_of_mem hu, tilted, indicator_of_mem hu, mul_one, smul_eq_mul, Tilt,
      Complex.ofReal_exp, ← Complex.exp_add, point_apply, real_inner_comm ξ u]
    congr 1
    push_cast
    ring
  · simp [tilted, hu]

end Matheron.Liu
