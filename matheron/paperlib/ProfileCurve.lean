import FourDirections
import RadialProfiles

/-! The area transform determines the analytic radius used in the test.
No analyticity of the family's chord densities is required. -/
open Set MeasureTheory Matheron.FourRays
open scoped Real
noncomputable section
namespace Matheron.Boundary
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Set E} {μ : E ≃L[ℝ] (ℝ × ℝ)} {β γ : ℝ}

def areaRay (T : Set E) (μ : E ≃L[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ) (s : ℝ) : ℂ :=
  ∫ p in T, wave μ (fun _ => s) v p

def firstZero (T : Set E) (μ : E ≃L[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ) :=
  firstRadius (areaRay T μ v)

theorem angle_transform (T : Set E) (μ : E ≃L[ℝ] (ℝ × ℝ)) (r : ℝ → ℝ) (t : ℝ) :
    exponentialTransform T (radialForm μ r t) = areaRay T μ (rayDir t) (r t) := by
  simp only [exponentialTransform,radial_apply,areaRay,wave,rayDir]

theorem area_joint (body : Body T) (μ : E ≃L[ℝ] (ℝ × ℝ)) :
    AnalyticOnNhd ℝ (fun z : ℝ × ℝ => (areaRay T μ (rayDir z.1) z.2).re) univ := by
  let v (z : ℝ × ℝ) := radialForm μ (fun _ => z.2) z.1
  have eq : (fun z : ℝ × ℝ => (areaRay T μ (rayDir z.1) z.2).re) =
      fun z => (exponentialTransform T (v z)).re := by
    funext z
    unfold v
    rw [angle_transform]
  rw [eq]
  intro z _
  have x : AnalyticAt ℝ (fun s : ℝ × ℝ => s.1) z := analyticAt_fst
  have y : AnalyticAt ℝ (fun s : ℝ × ℝ => s.2) z := analyticAt_snd
  have hv : AnalyticAt ℝ v z := by
    unfold v radialForm
    exact y.fun_smul (((Real.analyticAt_cos.comp x).fun_smul analyticAt_const).fun_add
      ((Real.analyticAt_sin.comp x).fun_smul analyticAt_const))
  exact (Complex.reCLM.analyticAt _).comp
    (((Liu.transform_entire body (v z) (mem_univ _)).restrictScalars (𝕜 := ℝ)).comp hv)

/-- Geometric inputs for the analytic part of the four-direction argument. -/
def SectionProfiles (T : Set E) (μ : E ≃L[ℝ] (ℝ × ℝ)) : Prop :=
  ∃ h : ℝ → ℝ, Continuous h ∧ ∀ t, HasProfile (areaRay T μ (rayDir t)) (h t)

theorem SectionProfiles.analytic (hp : SectionProfiles T μ) (body : Body T) :
    AnalyticOnNhd ℝ (firstZero T μ ∘ rayDir) univ := by
  obtain ⟨_,cont,profiles⟩ := hp
  exact analytic_first cont (area_joint body μ) profiles

theorem SectionProfiles.zero (hp : SectionProfiles T μ) (t : ℝ) :
    (∫ y in T, Complex.exp (radialForm μ (firstZero T μ ∘ rayDir) t y)) = 0 := by
  obtain ⟨_,_,profiles⟩ := hp
  exact (angle_transform T μ (firstZero T μ ∘ rayDir) t).trans (profiles t).first.2

theorem SectionProfiles.finite (hp : SectionProfiles T μ) (body : Body T)
    (test : FourDirections T μ (firstZero T μ ∘ rayDir) β γ)
    (σ : Measure ↥(frontier T)) [IsProbabilityMeasure σ] :
    {v : ℝ × ℝ | v.1^2+v.2^2 = 1 ∧ (∫ p : ↥(frontier T), wave μ (firstZero T μ) v p ∂σ) = 0}.Finite :=
  test.finite body.compact (hp.analytic body) σ

theorem SectionProfiles.uncovered (hp : SectionProfiles T μ) (body : Body T)
    (test : FourDirections T μ (firstZero T μ ∘ rayDir) β γ)
    {ι : Type} [Countable ι] (σ : ι → Measure ↥(frontier T)) (prob : ∀ i, IsProbabilityMeasure (σ i)) :
    ∃ v : ℝ × ℝ, v.1^2+v.2^2 = 1 ∧
      ∀ i, (∫ p : ↥(frontier T), wave μ (firstZero T μ) v p ∂σ i) ≠ 0 :=
  test.uncovered body.compact (hp.analytic body) σ prob

end Matheron.Boundary
