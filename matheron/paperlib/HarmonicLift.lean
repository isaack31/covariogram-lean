import HarmonicProduct

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open InnerProductSpace Complex

theorem harmonic_of_phases {f : ℂ → ℂ}
    (h : ∀ a : ℂ, ‖a‖ = 1 → SubApprox (fun z => (a * f z).re)) (c : ℂ) :
    HarmonicAt f c := by
  have r : HarmonicAt (fun z => (f z).re) c := harmonic_of_subApprox
    (by simpa using h 1 (by simp)) (by simpa [Pi.neg_def] using h (-1) (by simp)) c
  have i : HarmonicAt (fun z => (f z).im) c := harmonic_of_subApprox
    (by simpa [mul_re] using h (-I) (by simp))
    (by simpa [Pi.neg_def, mul_re] using h I (by simp)) c
  have hi := i.comp_CLM (I • ofRealCLM)
  convert (r.comp_CLM ofRealCLM).add hi using 1
  funext z
  simp [mul_comm I]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- Holomorphy follows from harmonicity on polynomial discs and homogeneity.
The second disc is obtained from the first by multiplying it by an affine scalar. -/
theorem analytic_of_homogeneous_harmonic {F : W → ℂ} {n : ℕ} (hn : 0 < n)
    (hc : Continuous F) (hom : ∀ t : ℂ, ∀ v, F (t • v) = t^n * F v)
    (harm : ∀ γ : ℂ → W, Differentiable ℂ γ → ∀ z, HarmonicAt (F ∘ γ) z)
    (x : W) : AnalyticAt ℂ F x := by
  let e := (Module.finBasis ℂ W).equivFunL
  have a : AnalyticAt ℂ (F ∘ e.symm) (e x) := by
    refine (hc.comp e.symm.continuous).continuousOn.analyticAt_of_differentiableAt_update
      (s := univ) univ_mem ?_
    intro y _ i
    let γ : ℂ → W := fun z => e.symm (Function.update y i z)
    have d : Differentiable ℂ γ := by
      intro z
      exact e.symm.differentiableAt.comp z
        (show DifferentiableAt ℂ (fun z => Function.update y i z) z by
          apply differentiableAt_pi.mpr
          intro j
          by_cases h : j = i
          · subst j; simp
          · simp [Function.update_of_ne h])
    let g : ℂ → ℂ := fun z => 1 + (z - y i)
    have dg : HasDerivAt g 1 (y i) := by
      exact ((hasDerivAt_id' (y i)).sub_const (y i)).const_add (1:ℂ)
    have ap : AnalyticAt ℂ (fun z => g z ^ n) (y i) := by unfold g; fun_prop
    have ne : deriv (fun z => g z ^ n) (y i) ≠ 0 := by
      change deriv (g ^ n) (y i) ≠ 0
      rw [(dg.pow n).deriv]
      simp [g, hn.ne']
    have hh := harm (fun z => g z • γ z) (by unfold g; fun_prop) (y i)
    have eq : F ∘ (fun z => g z • γ z) = (fun z => g z ^ n) * (F ∘ γ) :=
      funext fun z => hom (g z) (γ z)
    rw [eq] at hh
    exact (analytic_of_harmonic_product (harm γ d (y i)) ap ne hh).differentiableAt
  have id : (F ∘ e.symm) ∘ e = F := by ext v; simp
  exact id ▸ a.comp (e.analyticAt x)

end Matheron.Liu
