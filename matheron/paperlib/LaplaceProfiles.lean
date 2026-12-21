import LaplaceHinges

/-! Identification of the curvature formula with the normalized
Laplace transform in the open right half-plane. -/
open MeasureTheory Set Filter
noncomputable section
namespace Matheron.Contact

def normalizedLaplace (L : ℝ → ℝ) (z : ℂ) : ℂ :=
  z^2 * ∫ t in Ioi (0:ℝ), (L t : ℂ) * decay z t

namespace CurvatureProfile

variable (P : CurvatureProfile) [SFinite P.κ] {z : ℂ}

omit [SFinite P.κ] in
private theorem hinge_joint (hr : 0 < z.re) :
    Integrable (fun p : ℝ × ℝ => (min p.1 p.2 : ℝ) * decay z p.1)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod P.κ) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have w : Integrable (fun t => ‖decay z t‖ + ‖(t:ℂ)*decay z t‖) ν :=
    (decay_integrable hr).norm.add (laplace_linear hr).1.norm
  have ct : Continuous (fun p : ℝ × ℝ => (min p.1 p.2 : ℝ) * decay z p.1) := by
    unfold decay
    fun_prop
  refine (w.mul_prod P.moment).mono' ct.aestronglyMeasurable ?_
  have tpos : ∀ᵐ p : ℝ × ℝ ∂ν.prod P.κ, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have spos : ∀ᵐ p : ℝ × ℝ ∂ν.prod P.κ, 0 ≤ p.2 := Measure.quasiMeasurePreserving_snd.ae P.support
  filter_upwards [tpos,spos] with p pt ps
  have est : min p.1 p.2 ≤ (1+p.1) * min 1 p.2 := by
    rcases le_total 1 p.2 with he | he
    · rw [min_eq_left he,mul_one]
      linarith [min_le_left p.1 p.2]
    · rw [min_eq_right he]
      linarith [min_le_right p.1 p.2,mul_nonneg pt.le ps]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pt.le,
    abs_of_nonneg (le_min pt.le ps)]
  linarith only [mul_le_mul_of_nonneg_right est (norm_nonneg (decay z p.1))]

private theorem hinge_laplace (hr : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.ofReal (∫ s : ℝ, min t s ∂P.κ)*decay z t) (Ioi 0) ∧
    z^2 * (∫ t in Ioi (0:ℝ), Complex.ofReal (∫ s : ℝ, min t s ∂P.κ)*decay z t) =
      ∫ s : ℝ, 1 - Complex.exp (-(s:ℂ)*z) ∂P.κ := by
  let F (t s : ℝ) := (min t s : ℝ) * decay z t
  have h : Integrable (Function.uncurry F)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod P.κ) := P.hinge_joint hr
  have eq (t : ℝ) : (∫ s, F t s ∂P.κ) = Complex.ofReal (∫ s : ℝ, min t s ∂P.κ)*decay z t := by
    unfold F
    rw [integral_mul_const,integral_complex_ofReal]
  refine ⟨h.integral_prod_left.congr (Eventually.of_forall eq),?_⟩
  have e := integral_integral_swap (f := F) h
  simp_rw [eq] at e
  rw [e,← integral_const_mul]
  exact integral_congr_ae (P.support.mono fun _ ps => laplace_hinge hr ps)

theorem laplace_eq (hr : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (P.height t : ℂ)*decay z t) (Ioi 0) ∧
      normalizedLaplace P.height z = P.transform z := by
  have nz : z ≠ 0 := by intro e; simp [e] at hr
  obtain ⟨lint,lin⟩ := laplace_linear hr
  obtain ⟨hint,hi⟩ := P.hinge_laplace hr
  have base := (decay_integrable hr).const_mul (P.m:ℂ)
  have linear := lint.const_mul (P.b:ℂ)
  have eq (t : ℝ) : (P.height t : ℂ)*decay z t =
      (P.m:ℂ)*decay z t + (P.b:ℂ)*((t:ℂ)*decay z t) +
        Complex.ofReal (∫ s : ℝ, min t s ∂P.κ)*decay z t := by
    rw [height,Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  constructor
  · exact ((base.add linear).add hint).congr (Eventually.of_forall fun t => (eq t).symm)
  · unfold normalizedLaplace transform
    simp_rw [eq]
    have affine : IntegrableOn (fun t : ℝ => (P.m:ℂ)*decay z t + (P.b:ℂ)*((t:ℂ)*decay z t))
        (Ioi 0) := base.add linear
    rw [integral_add affine hint,integral_add base linear,integral_const_mul,
      integral_const_mul,integral_decay hr,lin,mul_add,hi]
    congr 1
    field_simp

end CurvatureProfile
end Matheron.Contact
