import HarmonicComparison

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open InnerProductSpace Complex

/-- Twice the Wirtinger derivative with respect to z. -/
def dz (F : ℂ → ℂ) (z : ℂ) := fderiv ℝ F z 1 - I * fderiv ℝ F z I

theorem analytic_dz {F : ℂ → ℂ} {c : ℂ} (h : HarmonicAt F c) :
    AnalyticAt ℂ (dz F) c := by
  have a := _root_.HarmonicAt.analyticAt_complex_partial (h.comp_CLM reCLM)
  have b := _root_.HarmonicAt.analyticAt_complex_partial (h.comp_CLM imCLM)
  apply (a.add ((analyticAt_const (v := I)).mul b)).congr
  filter_upwards [h.eventually] with z hz
  have d := hz.1.differentiableAt two_ne_zero
  simp only [Pi.add_apply, Pi.mul_apply, fderiv_comp z reCLM.differentiableAt d,
    fderiv_comp z imCLM.differentiableAt d, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, reCLM_apply, imCLM_apply, dz]
  conv_rhs =>
    lhs; rw [← re_add_im (fderiv ℝ F z 1)]
  conv_rhs =>
    rhs; rhs; rw [← re_add_im (fderiv ℝ F z I)]
  ring

theorem analytic_of_harmonic_product {F g : ℂ → ℂ} {c : ℂ}
    (hf : HarmonicAt F c) (hg : AnalyticAt ℂ g c) (hne : deriv g c ≠ 0)
    (hp : HarmonicAt (g * F) c) : AnalyticAt ℂ F c := by
  have ha := ((analytic_dz hp).sub (hg.mul (analytic_dz hf))).div
    ((analyticAt_const (v := (2 : ℂ))).mul hg.deriv) (mul_ne_zero two_ne_zero hne)
  apply ha.congr
  filter_upwards [hf.eventually, hg.eventually_analyticAt,
    hg.deriv.continuousAt.eventually_ne hne] with z hF hG hn
  have d := hG.differentiableAt
  simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, dz,
    fderiv_mul (d.restrictScalars ℝ) (hF.1.differentiableAt two_ne_zero),
    add_apply, smul_apply, smul_eq_mul,
    show ∀ t, fderiv ℝ g z t = t * deriv g z from fun t => by
      rw [d.fderiv_restrictScalars ℝ, d.hasDerivAt.hasFDerivAt.fderiv]; rfl]
  apply (div_eq_iff (mul_ne_zero two_ne_zero hn)).mpr
  linear_combination - (deriv g z * F z) * I_sq

end Matheron.Liu
