import JohnBounds
import BranchZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Four prescribed frequencies give a sign test. For a real analytic
radius they control the zero directions of every boundary probability. -/
open Set MeasureTheory Matheron.FourRays
open scoped Real
noncomputable section
namespace Matheron.Boundary

def rayDir (t : ℝ) : ℝ × ℝ := (Real.cos t, Real.sin t)

theorem dir_angle (v : ℝ × ℝ) (hv : v.1^2 + v.2^2 = 1) :
    ∃ t ∈ Icc (-π) π, rayDir t = v := by
  let z : ℂ := ⟨v.1,v.2⟩
  have unit : ‖z‖ = 1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (v.1*v.1+v.2*v.2) = 1
    rw [← sq,← sq,hv,Real.sqrt_one]
  have ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  refine ⟨z.arg,⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩,?_⟩
  unfold rayDir
  rw [Complex.cos_arg ne,Complex.sin_arg,unit,div_one,div_one]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} {u : ℝ → E →L[ℝ] ℂ}

def radialForm (μ : E ≃L[ℝ] (ℝ × ℝ)) (r : ℝ → ℝ) (t : ℝ) : E →L[ℝ] ℂ :=
  let X := Complex.I • (Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp μ.toContinuousLinearMap))
  let Z := Complex.I • (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp μ.toContinuousLinearMap))
  r t • (Real.cos t • X + Real.sin t • Z)

theorem radial_analytic (μ : E ≃L[ℝ] (ℝ × ℝ)) {r : ℝ → ℝ} (an : AnalyticOnNhd ℝ r univ) :
    AnalyticOnNhd ℝ (radialForm μ r) univ := by
  intro t ht
  unfold radialForm
  exact (an t ht).fun_smul ((Real.analyticAt_cos.fun_smul analyticAt_const).fun_add
    (Real.analyticAt_sin.fun_smul analyticAt_const))

theorem radial_apply (μ : E ≃L[ℝ] (ℝ × ℝ)) (r : ℝ → ℝ) (t : ℝ) (p : E) :
    radialForm μ r t p = ↑(r t * (Real.cos t * (μ p).1 + Real.sin t * (μ p).2)) * Complex.I := by
  change (r t) • (Real.cos t • (Complex.I * (μ p).1) + Real.sin t • (Complex.I * (μ p).2)) = _
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add]
  ring

private theorem four_terms (μ : E ≃L[ℝ] (ℝ × ℝ)) {i j k l a b d e : ℝ}
    (fi : ∀ p, u i p = ↑(a*(μ p).1) * Complex.I)
    (fj : ∀ p, u j p = ↑(b*(μ p).2) * Complex.I)
    (fk : ∀ p, u k p = ↑(d*((μ p).1+(μ p).2)) * Complex.I)
    (fl : ∀ p, u l p = ↑(e*((μ p).1-(μ p).2)) * Complex.I)
    (neg : ∀ p ∈ frontier T, sumCos (μ p).1 (μ p).2 a b d e < 0) :
    SignTest T u := by
  classical
  let S : Finset ℝ := {i,j,k,l}
  let w (x c t : ℝ) := if t = x then c else 0
  refine ⟨S,fun t => w i 2 t + w j 2 t + w k 1 t + w l 1 t,fun p hp => ?_⟩
  have pick (x : ℝ) (hx : x ∈ S) (c : ℝ) :
      (∑ t ∈ S, w x c t * (Complex.exp (u t p)).re) = c * (Complex.exp (u x p)).re := by
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [w]
    · intro t _ htx
      simp [w,htx]
  simp only [add_mul,Finset.sum_add_distrib]
  rw [pick i (by simp [S]),pick j (by simp [S]),pick k (by simp [S]),pick l (by simp [S]),
    fi p,fj p,fk p,fl p]
  simpa only [sumCos,Complex.exp_ofReal_mul_I_re,one_mul] using neg p hp

/-- Only boundary inclusions and four values of the radius enter this test.
The two diagonal frequencies are in the coordinates (1,±1). -/
structure FourDirections (T : Set E) (μ : E ≃L[ℝ] (ℝ × ℝ)) (r : ℝ → ℝ) (β γ : ℝ) : Prop where
  ordered : Ordered β γ
  contact : ∀ p ∈ frontier T, Strips β γ (μ p).1 (μ p).2
  freq : Bands 229 (r 0) (r (π/2)) (r (π/4)*(√2/2)) (r (-(π/4))*(√2/2))

variable {μ : E ≃L[ℝ] (ℝ × ℝ)} {r : ℝ → ℝ} {β γ : ℝ}

theorem FourDirections.sign (h : FourDirections T μ r β γ) : SignTest T (radialForm μ r) := by
  refine four_terms μ (i := 0) (j := π/2) (k := π/4) (l := -(π/4))
    ?_ ?_ ?_ ?_ (fun p hp => negative h.ordered (h.contact p hp) h.freq)
  all_goals
    intro p
    rw [radial_apply]
    simp only [Real.cos_zero,Real.sin_zero,Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_neg,
      Real.sin_neg,Real.cos_pi_div_four,Real.sin_pi_div_four]
    congr 2
    ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def wave (μ : E ≃L[ℝ] (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (p : E) : ℂ :=
  Complex.exp (↑(ρ v * (v.1 * (μ p).1 + v.2 * (μ p).2)) * Complex.I)

variable {ρ : ℝ × ℝ → ℝ}

theorem FourDirections.finite (h : FourDirections T μ (ρ ∘ rayDir) β γ) (kt : IsCompact T)
    (an : AnalyticOnNhd ℝ (ρ ∘ rayDir) univ) (σ : Measure ↥(frontier T)) [IsProbabilityMeasure σ] :
    {v : ℝ × ℝ | v.1^2+v.2^2 = 1 ∧ (∫ p : ↥(frontier T), wave μ ρ v p ∂σ) = 0}.Finite := by
  have fin := h.sign.finite kt (radial_analytic μ an) σ (show IsCompact (Icc (-π) π) from isCompact_Icc)
  apply (fin.image rayDir).subset
  rintro v ⟨hv,hv'⟩
  obtain ⟨t,ht,rfl⟩ := dir_angle v hv
  refine ⟨t,⟨ht,?_⟩,rfl⟩
  simpa only [radial_apply,Function.comp_apply,wave,rayDir] using hv'

theorem FourDirections.uncovered (h : FourDirections T μ (ρ ∘ rayDir) β γ) (kt : IsCompact T)
    (an : AnalyticOnNhd ℝ (ρ ∘ rayDir) univ) {ι : Type} [Countable ι]
    (σ : ι → Measure ↥(frontier T)) (prob : ∀ i, IsProbabilityMeasure (σ i)) :
    ∃ v : ℝ × ℝ, v.1^2+v.2^2 = 1 ∧ ∀ i, (∫ p : ↥(frontier T), wave μ ρ v p ∂σ i) ≠ 0 := by
  obtain ⟨t,ht⟩ := h.sign.uncovered kt (radial_analytic μ an) σ prob
  refine ⟨rayDir t,Real.cos_sq_add_sin_sq t,?_⟩
  simpa only [radial_apply,Function.comp_apply,wave,rayDir] using ht

end Matheron.Boundary
