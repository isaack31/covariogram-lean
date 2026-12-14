import CosineEscape
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Choose

/-! The final oscillation test only needs one positive root per band.
The zeroth frequency is an auxiliary value, never a root hypothesis. -/
open MeasureTheory Filter Real
open scoped ENNReal
noncomputable section
namespace Matheron.Corner

def defectMass (m : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (1 - cos (t * v)) ∂m

theorem cosine_band (m : Measure ℝ) (mass : m Set.univ = ∞)
    (support : ∀ᵐ v ∂m, 0 < v ∧ π*v ≤ 1/4)
    {M : ℝ≥0∞} (finite : M ≠ ∞) :
    ∃ j : ℕ, 0 < j ∧ ∀ t : ℝ, |t - j*π| ≤ π → M < defectMass m t := by
  by_contra! h
  have witness : ∀ j : ℕ, ∃ t : ℝ, |t - j*π| ≤ π ∧ defectMass m t ≤ M := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨0,by simpa using Real.pi_pos.le,by simp [defectMass]⟩
    · exact h j hj
  choose r grid bounded using witness
  obtain ⟨j,hj⟩ := cosine_escape grid m mass support finite
  exact (not_lt_of_ge (bounded j)) hj

variable {X : Type*} [MeasurableSpace X]

def phase (μ : Measure X) (s : X → ℝ) (t : ℝ) : ℂ :=
  ∫ x, Complex.exp (↑(t * s x) * Complex.I) ∂μ

private theorem phase_re (μ : Measure X) [IsFiniteMeasure μ]
    {s : X → ℝ} (hs : Measurable s) (t : ℝ) :
    (phase μ s t).re = ∫ x, cos (t * s x) ∂μ := by
  have int : Integrable (fun x => Complex.exp (↑(t * s x) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I (t * s x)).le)
  have h : (∫ x, (Complex.exp (↑(t * s x) * Complex.I)).re ∂μ) =
      (phase μ s t).re := integral_re int
  simpa only [Complex.exp_ofReal_mul_I_re] using h.symm

/-- Under the two cosine estimates, the zeros of Z on the indicated ray
cannot all be covered by zeros of the two Fourier transforms. -/
theorem common_frequency (m : Measure ℝ) (mass : m Set.univ = ∞)
    (support : ∀ᵐ v ∂m, 0 < v ∧ π*v ≤ 1/4)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : X → ℝ} (hs : Measurable s) (Z : ℝ → ℂ)
    (roots : ∀ j : ℕ, 0 < j → ∃ t : ℝ, π < t ∧ |t - j*π| ≤ π ∧ Z t = 0)
    (C M : ℝ) (estimate : ∀ t : ℝ, π < t → Z t = 0 → ∀ ρ : Measure X, ρ = μ ∨ ρ = ν →
      defectMass m t ≤ ENNReal.ofReal (M + C * t * |∫ x, cos (t * s x) ∂ρ|)) :
    ∃ t, π < t ∧ Z t = 0 ∧ phase μ s t * phase ν s t ≠ 0 := by
  obtain ⟨j,hj,H⟩ := cosine_band (M := ENNReal.ofReal M) m mass support ENNReal.ofReal_ne_top
  obtain ⟨t,htπ,grid,ht⟩ := roots j hj
  have nz (ρ : Measure X) [IsFiniteMeasure ρ] (hρ : ρ = μ ∨ ρ = ν) : phase ρ s t ≠ 0 := by
    intro zero
    have bound := estimate t htπ ht ρ hρ
    rw [← phase_re ρ hs t,zero,Complex.zero_re,abs_zero,mul_zero,add_zero] at bound
    exact (not_lt_of_ge bound) (H t grid)
  exact ⟨t,htπ,ht,mul_ne_zero (nz μ (Or.inl rfl)) (nz ν (Or.inr rfl))⟩

end Matheron.Corner
