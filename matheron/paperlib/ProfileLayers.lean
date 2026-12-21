import ProfileEnergy
import AbelChords
import ChordRepresentation

/-! Layer integration connects the ordinary bounded-domain oscillatory
integral with the Abel limit of its chord-length transform. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
noncomputable section
namespace Matheron.Contact
variable {J : Set ℝ} {φ : ℝ → ℝ} {b : ℝ}

def phaseCut (J : Set ℝ) (φ : ℝ → ℝ) (t : ℝ) : Set ℝ := {x | x ∈ J ∧ φ x ≤ t}

def phaseLength (J : Set ℝ) (φ : ℝ → ℝ) (t : ℝ) := volume.real (phaseCut J φ t)

theorem phase_layers (m : MeasurableSet J) (fin : volume J ≠ ⊤)
    (hφ : Measurable φ) (nn : ∀ x ∈ J, 0 ≤ φ x) {z : ℂ} (hr : 0 < z.re) :
    normalizedLaplace (phaseLength J φ) z = z * ∫ x in J, decay z (φ x) := by
  let μ := (volume : Measure ℝ).restrict J
  let ν := (volume : Measure ℝ).restrict (Ici 0)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr fin
  let F (x t : ℝ) := (Ici (φ x)).indicator (decay z) t
  have int : Integrable (decay z) ν :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (decay_integrable hr)
  have joint : Integrable (Function.uncurry F) (μ.prod ν) := by
    have ms := measurableSet_le (hφ.comp (measurable_fst (β := ℝ))) measurable_snd
    exact (int.comp_snd μ).indicator ms
  have left : (fun x => ∫ t, F x t ∂ν) =ᵐ[μ] fun x => decay z (φ x) / z := by
    filter_upwards [ae_restrict_mem m] with x hx
    unfold F ν decay
    rw [setIntegral_indicator measurableSet_Ici,Ici_inter_Ici,max_eq_right (nn x hx),
      integral_Ici_eq_integral_Ioi,integral_exp_mul_complex_Ioi
        (by simpa using hr : (-z).re < 0),neg_div_neg_eq]
  have right (t : ℝ) : (∫ x, F x t ∂μ) = (phaseLength J φ t : ℂ) * decay z t := by
    have id (x : ℝ) : F x t = {u | φ u ≤ t}.indicator (fun _ => decay z t) x := by
      simp only [F,indicator_apply,mem_Ici,mem_ofPred_eq]
    unfold μ
    simp_rw [id]
    rw [setIntegral_indicator (measurableSet_le hφ measurable_const),setIntegral_const,
      Complex.real_smul]
    rfl
  have e := integral_integral_swap (f := F) joint
  rw [integral_congr_ae left,integral_div] at e
  simp_rw [right] at e
  unfold ν at e
  rw [integral_Ici_eq_integral_Ioi] at e
  rw [normalizedLaplace,← e]
  have nz : z ≠ 0 := by intro h; simp [h] at hr
  unfold μ
  field_simp

theorem phase_abel (m : MeasurableSet J) (fin : volume J ≠ ⊤)
    (hφ : Measurable φ) (nn : ∀ x ∈ J, 0 ≤ φ x) (P : CurvatureProfile) [SFinite P.κ]
    (repr : ∀ t > 0, P.height t = phaseLength J φ t) :
    P.transform Complex.I = Complex.I * profileWave J φ 1 0 := by
  let : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr fin
  let z (ε : ℝ) := Complex.I + ε
  have lim : Tendsto z (𝓝[>] 0) (𝓝 Complex.I) := by
    simpa [z] using (show Continuous z by unfold z; fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have inside : Tendsto (fun ε => ∫ x in J, decay (z ε) (φ x)) (𝓝[>] 0)
      (𝓝 (∫ x in J, decay Complex.I (φ x))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun ε =>
        ((show Continuous (decay (z ε)) by unfold decay; fun_prop).measurable.comp
          hφ).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε he
      filter_upwards [ae_restrict_mem m] with x hx
      rw [decay,Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]
      have h : 0 < (z ε).re := by simpa [z] using (show 0 < ε from he)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.le) (nn x hx)
    · exact integrable_const _
    · refine Eventually.of_forall fun x => ?_
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        (lim.neg.mul_const ((φ x):ℂ))
  have eq : profileWave J φ 1 0 = ∫ x in J, decay Complex.I (φ x) := by
    simp only [profileWave,Complex.ofReal_one,one_mul,zero_mul,zero_sub,Complex.ofReal_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [decay,neg_mul,neg_mul,mul_comm]
  rw [eq]
  apply tendsto_nhds_unique (P.abel (z := Complex.I) (by simp) (by simp))
  refine (lim.mul inside).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hr : 0 < (z ε).re := by simpa [z] using (show 0 < ε from he)
  rw [← phase_layers m fin hφ nn hr]
  unfold normalizedLaplace
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [repr t ht]

end Matheron.Contact
