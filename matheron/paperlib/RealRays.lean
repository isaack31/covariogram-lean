import Subproducts
import LineFactors

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
local notation "V" => E →L[ℝ] ℂ

/-! Bounds at all complex parameters of a line with real direction. -/

variable {u : E →L[ℝ] ℂ} {R : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem real_form (hu : bar u = u) (x : E) : ((u x).re : ℂ) = u x := by
  have h : conj (u x) = u x := DFunLike.congr_fun hu x
  have im := congrArg Complex.im h
  rw [Complex.conj_im] at im
  exact Complex.ext (by simp) (by simp; linarith)

theorem real_ray_laplace (hK : Body K) (hu : bar u = u) (bd : ∀ x ∈ K, ‖x‖ ≤ R) :
    LaplaceRay (ray K u) (R * ‖u‖) := by
  have hp := vol_pos hK
  refine ⟨ray_valid hK u, fun z => ?_, fun r => ?_⟩
  · rw [ray, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
      inv_mul_le_iff₀ hp, mul_comm (volume.real K)]
    apply norm_setIntegral_le_of_norm_le_const hK.compact.measure_lt_top
    intro x hx
    rw [Complex.norm_exp, Real.exp_le_exp]
    change (z * u x).re ≤ _
    rw [← real_form hu x, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, mul_comm R, mul_comm _ |z.re|]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((u.le_opNorm x).trans (mul_le_mul_of_nonneg_left (bd x hx) (norm_nonneg _)))) (abs_nonneg _)
  · let g := fun x => r * (u x).re
    have e : (fun x => Complex.exp (((r:ℂ) • u) x)) =
        fun x => ((Real.exp (g x) : ℝ) : ℂ) := by
      funext x
      rw [Complex.ofReal_exp]
      unfold g
      rw [Complex.ofReal_mul, real_form hu]
      rfl
    let : NeZero (volume.restrict K) := ⟨by
      intro hx
      have h := congrArg (fun μ : Measure E => μ.real univ) hx
      simp [Measure.real] at h
      exact hp.ne' h⟩
    have int : IntegrableOn (fun x => Real.exp (g x)) K :=
      (show Continuous (fun x => Real.exp (g x)) by unfold g; fun_prop).continuousOn.integrableOn_compact
        hK.compact
    rw [ray, exponentialTransform, e, integral_complex_ofReal]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'))
      (Complex.ofReal_ne_zero.mpr (integral_exp_pos int).ne')

/-- Both raw products satisfy a common growth estimate on every real
direction, including the directions with additional common zeros. -/
theorem real_products_bound (hK : Body K) (hL : Body L) (hu : bar u = u)
    (bd : ∀ x ∈ K, ‖x‖ ≤ R) (z : ℂ) :
    ‖first K L u z‖ ≤ Real.exp (2 * (R * ‖u‖) * ‖z‖) ∧
    ‖second K L u z‖ ≤ Real.exp (2 * (R * ‖u‖) * ‖z‖) := by
  have inv {M : Set E} (h : Body M) (a : ℂ) : mult (ray M u) (conj a) = mult (ray M u) a := by
    have e := (ray_valid h u).mult_conj (ray_valid h (bar u)) (ray_conj M u) a
    rw [hu] at e
    exact e.symm
  have g := real_ray_laplace hK hu bd
  constructor
  · exact g.subproduct (m := common (ray K u) (ray L u)) (fun _ => min_le_left _ _)
      (fun a => by unfold common; rw [inv hK, inv hL]) z
  · exact g.subproduct (m := rest (ray K u) (ray L u)) (fun _ => Nat.sub_le _ _)
      (fun a => by unfold rest; rw [inv hK, inv hL]) z

end Matheron.Liu
