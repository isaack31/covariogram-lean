import Spectral

/-! For a finite phase domain the change x = b u converts H_b into
the Fourier transform of a function of squared energy b times the length
of the domain. No smoothness assumption on the phase is needed. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal FourierTransform ComplexConjugate Topology
noncomputable section
namespace Matheron.Contact
variable {J : Set ℝ} {φ : ℝ → ℝ} {b : ℝ}

def profileWave (J : Set ℝ) (φ : ℝ → ℝ) (b t : ℝ) : ℂ :=
  (b : ℂ) * ∫ u in J, Complex.exp (↑(b * (t*u-φ u)) * Complex.I)

def phaseWeight (J : Set ℝ) (φ : ℝ → ℝ) (b : ℝ) : ℝ → ℂ :=
  J.indicator (fun u => Complex.exp (↑(-b * φ u) * Complex.I))

theorem phase_integrable (m : MeasurableSet J) (fin : volume J ≠ ⊤)
    (hφ : Measurable φ) (b : ℝ) : Integrable (phaseWeight J φ b) := by
  let : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr fin
  apply IntegrableOn.integrable_indicator _ m
  refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (((Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul hφ)).mul measurable_const).cexp).aestronglyMeasurable
  · exact (Complex.norm_exp_ofReal_mul_I _).le

private theorem phase_norm (J : Set ℝ) (φ : ℝ → ℝ) (b x : ℝ) :
    ‖phaseWeight J φ b x‖ = J.indicator (fun _ => (1:ℝ)) x := by
  by_cases hx : x ∈ J
  · rw [phaseWeight,indicator_of_mem hx,indicator_of_mem hx,Complex.norm_exp_ofReal_mul_I]
  simp [phaseWeight,hx]

def scaledPhase (J : Set ℝ) (φ : ℝ → ℝ) (b x : ℝ) :=
  phaseWeight J φ b (b⁻¹*x)

theorem scaled_phase_lp (m : MeasurableSet J) (fin : volume J ≠ ⊤) (hφ : Measurable φ)
    (hb : 0 < b) : Integrable (scaledPhase J φ b) ∧ MemLp (scaledPhase J φ b) 2 := by
  have i : Integrable (scaledPhase J φ b) :=
    (phase_integrable m fin hφ b).comp_mul_left' (inv_ne_zero hb.ne')
  refine ⟨i,(memLp_two_iff_integrable_sq_norm i.aestronglyMeasurable).mpr (i.norm.congr ?_)⟩
  filter_upwards with x
  simp only [scaledPhase,phase_norm]
  by_cases hx : b⁻¹*x ∈ J <;> simp [hx]

theorem scaled_phase_energy (m : MeasurableSet J) (φ : ℝ → ℝ) (hb : 0 < b) :
    (∫ x, ‖scaledPhase J φ b x‖ ^ 2) = b * volume.real J := by
  have sq (x : ℝ) : ‖phaseWeight J φ b x‖ ^ 2 = J.indicator (fun _ => (1:ℝ)) x := by
    rw [phase_norm]
    by_cases hx : x ∈ J <;> simp [hx]
  simp only [scaledPhase,sq]
  rw [Measure.integral_comp_inv_mul_left,abs_of_pos hb,integral_indicator_const _ m]
  simp

theorem scaled_phase_fourier (m : MeasurableSet J) (φ : ℝ → ℝ) (hb : 0 < b) (ξ : ℝ) :
    𝓕 (scaledPhase J φ b) ξ = profileWave J φ b (-2*Real.pi*ξ) := by
  let g (u : ℝ) := Complex.exp (↑(-2*Real.pi*(b*u)*ξ) * Complex.I) * phaseWeight J φ b u
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ x, g (b⁻¹*x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [g,scaledPhase,mul_inv_cancel_left₀ hb.ne',smul_eq_mul]
    _ = _ := by
      rw [Measure.integral_comp_inv_mul_left,abs_of_pos hb,Complex.real_smul,profileWave,
        ← integral_indicator m]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ J
      · unfold g phaseWeight
        rw [indicator_of_mem hx,indicator_of_mem hx,← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp [g,phaseWeight,hx]

theorem profile_scale_unique {a : ℝ} (m : MeasurableSet J) (fin : volume J ≠ ⊤)
    (pos : 0 < volume.real J) (hφ : Measurable φ) (ha : 0 < a) (hb : 0 < b)
    (eq : ∀ t, ‖profileWave J φ a t‖ = ‖profileWave J φ b t‖) : a = b := by
  obtain ⟨i,s⟩ := scaled_phase_lp m fin hφ ha
  obtain ⟨j,r⟩ := scaled_phase_lp m fin hφ hb
  have e := equal_energy i s j r (fun ξ => by
    rw [scaled_phase_fourier m φ ha,scaled_phase_fourier m φ hb,eq])
  rw [scaled_phase_energy m φ ha,scaled_phase_energy m φ hb] at e
  exact mul_right_cancel₀ pos.ne' e

end Matheron.Contact
