import PWContour

open MeasureTheory Set Metric Filter
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ

/-- Gaussian regularization, in the real frequencies used by mathlib. -/
def damp (f : E → ℂ) (t : ℝ) (ξ : E) :=
  (Real.exp (-(t⁻¹) * ‖ξ‖ ^ 2) : ℂ) * f ξ

def phaseG (t : ℝ) (x ξ : E) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * ((⟪ξ,x⟫ : ℂ) + z * (‖x‖ : ℂ)^2)) * Complex.I -
    (↑(t⁻¹) : ℂ) * ((‖ξ‖ : ℂ)^2 + 2 * z * (⟪ξ,x⟫ : ℂ) + z^2 * (‖x‖ : ℂ)^2)

def moved (F : V → ℂ) (t : ℝ) (x ξ : E) (z : ℂ) :=
  Complex.exp (phaseG t x ξ z) * F (point ξ 0 + z • point x 0)

theorem phaseG_re (t : ℝ) (x ξ : E) (z : ℂ) :
    (phaseG t x ξ z).re = -2 * Real.pi * z.im * ‖x‖^2 -
      t⁻¹ * (‖ξ‖^2 + 2 * z.re * ⟪ξ,x⟫ + (z.re^2 - z.im^2)*‖x‖^2) := by
  simp [phaseG, pow_two, Complex.mul_re, Complex.mul_im]
  ring

theorem moved_real (F : V → ℂ) (t : ℝ) (x ξ : E) (s : ℝ) :
    moved F t x ξ s =
      Complex.exp (↑(2 * Real.pi * ⟪ξ + s • x,x⟫) * Complex.I) •
        damp (fun u => coords F u 0) t (ξ + s • x) := by
  have ep : point ξ 0 + (s : ℂ) • point x 0 = point (ξ + s • x) 0 := by
    apply ContinuousLinearMap.ext
    intro u
    simp [point_apply, inner_add_left, real_inner_smul_left]
    ring
  rw [moved, ep, damp, smul_eq_mul, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_add_sq_real,
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold phaseG
  push_cast
  ring

theorem moved_differentiable {F : V → ℂ} (h : AnalyticOnNhd ℂ F univ)
    (t : ℝ) (x ξ : E) : Differentiable ℂ (moved F t x ξ) := by
  have d : Differentiable ℂ F := fun v => (h v (mem_univ _)).differentiableAt
  unfold moved phaseG
  fun_prop

theorem moved_continuous {F : V → ℂ} (h : AnalyticOnNhd ℂ F univ)
    (t : ℝ) (x : E) : Continuous (Function.uncurry (moved F t x)) := by
  have c := continuousOn_univ.mp h.continuousOn
  have cp : Continuous (fun p : E × ℂ => point p.1 0 + p.2 • point x 0) := by
    unfold point
    fun_prop
  have a : Continuous (fun p : E × ℂ => (⟪p.1,x⟫ : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)
  have b : Continuous (fun p : E × ℂ => (‖p.1‖ : ℂ)) := Complex.continuous_ofReal.comp continuous_fst.norm
  have e : Continuous (fun p : E × ℂ => phaseG t x p.1 p.2) :=
    ((continuous_const.mul (a.add (continuous_snd.mul continuous_const))).mul continuous_const).sub
      (continuous_const.mul (((b.pow 2).add ((continuous_const.mul continuous_snd).mul a)).add
        ((continuous_snd.pow 2).mul continuous_const)))
  exact e.cexp.mul (c.comp cp)

theorem rate_point {F : V → ℂ} {M R : ℝ} (m : 0 ≤ M) (r : 0 ≤ R)
    (b : ∀ v, ‖F v‖ ≤ M * Real.exp (R * ‖v‖)) (x ξ : E) (z : ℂ) :
    ‖F (point ξ 0 + z • point x 0)‖ ≤
      M * Real.exp (R * (‖(-2 * (Real.pi : ℂ) * Complex.I)‖ * ‖(axis (E := E))‖) *
        (‖ξ‖ + ‖z‖ * ‖x‖)) := by
  let c := ‖(-2 * (Real.pi : ℂ) * Complex.I)‖ * ‖(axis (E := E))‖
  have bound (u : E) : ‖point u 0‖ ≤ c * ‖u‖ := by
    simp only [point, map_zero, zero_add, norm_smul, c, mul_assoc]
    exact mul_le_mul_of_nonneg_left (axis.le_opNorm u) (norm_nonneg _)
  refine (b _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) m)
  rw [mul_assoc R]
  apply mul_le_mul_of_nonneg_left _ r
  apply (norm_add_le _ _).trans
  rw [norm_smul, mul_add, mul_left_comm _ ‖z‖]
  exact add_le_add (bound ξ) (mul_le_mul_of_nonneg_left (bound x) (norm_nonneg _))

end Matheron.Liu
