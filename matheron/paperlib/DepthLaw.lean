import DepthFlux
import LayerExtraction

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))} {hK : Body K}

/-- The mixture of exponentials with uniform frequency on [0,1] has
unit mass and dominates every admissible cutoff kernel. -/
def envelope := depthKernel (fun _ => 1)

theorem envelope_mass : (∫ s in Ioi (0 : ℝ), envelope s) = 1 := by
  rw [envelope,depth_mass continuous_const]
  simp

theorem envelope_regular : Continuous envelope ∧ (∀ s, 0 ≤ envelope s) ∧ Antitone envelope ∧
    Integrable envelope (volume.restrict (Ioi (0:ℝ))) :=
  kernel_regular continuous_const (fun _ => zero_le_one) (by simp)

theorem envelope_pos (s : ℝ) : 0 < envelope s := by
  unfold envelope depthKernel
  refine intervalIntegral.integral_pos zero_lt_one (by fun_prop)
    (fun r hr => mul_nonneg zero_le_one (mul_nonneg hr.1.le (Real.exp_pos _).le))
    ⟨1/2, by norm_num, ?_⟩
  positivity

theorem kernel_le_envelope (b : Cutoff) (s : ℝ) : depthKernel b s ≤ envelope s := by
  have cb : Continuous (fun r : ℝ => b r) := b.continuous
  apply intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous (fun r : ℝ => b r * (r * Real.exp (-r*s))) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun r : ℝ => 1 * (r * Real.exp (-r*s))) by fun_prop).intervalIntegrable _ _)
  intro r hr
  exact mul_le_mul_of_nonneg_right b.le_one (mul_nonneg hr.1 (Real.exp_pos _).le)

namespace BoundaryFrame
variable (B : BoundaryFrame hK)

def inverseWeight (z : S × ℝ) := ENNReal.ofReal (envelope z.2)⁻¹

theorem inverseWeight_meas : Measurable (inverseWeight (n := n)) :=
  (envelope_regular.1.measurable.comp measurable_snd).inv.ennreal_ofReal

theorem inverseWeight_real (z : S × ℝ) : (inverseWeight z).toReal = (envelope z.2)⁻¹ :=
  ENNReal.toReal_ofReal (inv_pos.mpr (envelope_pos _)).le

def projection (z : S × ℝ) : P := (B.dir z.1,z.2)

theorem projection_meas : Measurable B.projection :=
  (B.measurable_dir.comp measurable_fst).prodMk measurable_snd

private theorem ref_finite (T : ℝ) :
    (B.depths.withDensity inverseWeight) {z : S × ℝ | z.2 < T} ≠ ∞ := by
  let μ := B.law.prod (volume.restrict (Ioo 0 T))
  rw [withDensity_apply _ (measurableSet_lt measurable_snd measurable_const),B.depth_restrict]
  refine ne_top_of_le_ne_top (b := ∫⁻ _z, ENNReal.ofReal (envelope T)⁻¹ ∂μ) ?_ ?_
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  apply lintegral_mono_ae
  have a : ∀ᵐ z ∂μ, z.2 < T :=
    Measure.quasiMeasurePreserving_snd.ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => h.2)
  filter_upwards [a] with z hz
  apply ENNReal.ofReal_le_ofReal
  simpa only [one_div] using one_div_le_one_div_of_le (envelope_pos T)
    (envelope_regular.2.2.1 hz.le)

private theorem ref_tests (i : Fin n) (b : Cutoff) (ψ : C(V,ℝ)) :
    MemLp (layerTest b ψ i ∘ B.projection) 2 (B.depths.withDensity inverseWeight) := by
  obtain ⟨cb,pb,_⟩ := depth_regular b
  have c : Continuous (fun x : V => ψ x * x i) := by fun_prop
  obtain ⟨R,bd⟩ := (isCompact_sphere (0:V) 1).exists_bound_of_continuousOn c.continuousOn
  have m : Measurable (layerTest b ψ i ∘ B.projection) :=
    (show Continuous (layerTest b ψ i) by unfold layerTest; fun_prop).measurable.comp B.projection_meas
  apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
  rw [integrable_withDensity_iff inverseWeight_meas (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [inverseWeight_real]
  have w : Integrable (fun z : S × ℝ => envelope z.2 * R^2) B.depths :=
    (envelope_regular.2.2.2.comp_snd B.law).mul_const _
  refine w.mono' (((m.pow_const 2).mul
    (envelope_regular.1.measurable.comp measurable_snd).inv).aestronglyMeasurable) ?_
  filter_upwards with z
  have hp := envelope_pos z.2
  have r := bd (B.dir z.1) (B.normal z.1).property
  have e : (ψ (B.dir z.1) * B.dir z.1 i)^2 ≤ R^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) r 2
  simp only [Function.comp_apply,projection,layerTest,Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (inv_pos.mpr hp).le),
    mul_assoc,mul_pow,← div_eq_mul_inv,div_le_iff₀ hp]
  exact (mul_le_mul (pow_le_pow_left₀ (pb _) (kernel_le_envelope b _) 2) e
    (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

/-- Use the reciprocal of one kernel as the reference density. This
single law works for every cutoff and every positive scale. -/
def reference : LayerSpace n where
  law := B.depths.withDensity inverseWeight
  project := B.projection
  meas := B.projection_meas
  valid := by
    apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    have a : ∀ᵐ z ∂B.depths, 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioi)
    exact a.mono fun z hz => ⟨B.dir_unit _,hz⟩
  finite T _ := B.ref_finite T
  tests i b _ ψ := B.ref_tests i b ψ

theorem envelope_energy {g : S × ℝ → ℝ} (m : Measurable g)
    {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ T, 0 ≤ T → (∫⁻ z in {z : S × ℝ | z.2 < T},
      ENNReal.ofReal (g z ^ 2) ∂B.depths) ≤ ENNReal.ofReal (C*T)) :
    (∫⁻ z, ENNReal.ofReal ((envelope z.2 * g z)^2) ∂B.reference.law) ≤
      ENNReal.ofReal (C+1) := by
  let d := fun z => ENNReal.ofReal (g z ^ 2)
  have md : Measurable d := (m.pow_const 2).ennreal_ofReal
  have a : ∀ᵐ z ∂B.depths, 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioi)
  have ac : ∀ᵐ z ∂B.depths.withDensity d, 0 < z.2 :=
    a.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have cap (T : ℝ) (ht : 0 ≤ T) : B.depths.withDensity d {z | z.2 < T} ≤
      ENNReal.ofReal C * ENNReal.ofReal T := by
    rw [withDensity_apply _ (measurableSet_lt measurable_snd measurable_const),
      ← ENNReal.ofReal_mul hc]
    exact bound T ht
  obtain ⟨cw,pw,dw,iw⟩ := envelope_regular
  have b := kernel_bound ac ENNReal.ofReal_lt_top cap cw pw dw
  rw [← ofReal_integral_eq_lintegral_ofReal iw (.of_forall pw), envelope_mass,
    ENNReal.ofReal_one,mul_one,← ENNReal.ofReal_one,← ENNReal.ofReal_add hc zero_le_one,
    lintegral_withDensity_eq_lintegral_mul _ md
      (g := fun z => ENNReal.ofReal (envelope z.2))
      (cw.measurable.comp measurable_snd).ennreal_ofReal] at b
  refine le_trans (le_of_eq ?_) b
  change (∫⁻ z, _ ∂B.depths.withDensity inverseWeight) = _
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ inverseWeight_meas
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro z
  have p := envelope_pos z.2
  simp only [Pi.mul_apply,inverseWeight,d]
  rw [← ENNReal.ofReal_mul (inv_pos.mpr p).le,← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp

theorem lift_sample {g : S × ℝ → ℝ} (m : Measurable g) (p : ∀ z, 0 ≤ g z)
    {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ T, 0 ≤ T → (∫⁻ z in {z : S × ℝ | z.2 < T},
      ENNReal.ofReal (g z ^ 2) ∂B.depths) ≤ ENNReal.ofReal (C*T)) :
    ∃ u : Lp ℝ 2 B.reference.law, 0 ≤ u ∧ ‖u‖ ≤ Real.sqrt (C+1) ∧
      (u : S × ℝ → ℝ) =ᵐ[B.reference.law] (fun z => envelope z.2 * g z) := by
  let f := fun z : S × ℝ => envelope z.2 * g z
  have mf : Measurable f := (envelope_regular.1.measurable.comp measurable_snd).mul m
  have sq : 0 ≤ᵐ[B.reference.law] fun z => f z ^ 2 := .of_forall fun _ => sq_nonneg _
  have l := B.envelope_energy m hc bound
  have i : Integrable (fun z => f z ^ 2) B.reference.law :=
    ⟨(mf.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal sq).mpr (lt_of_le_of_lt l ENNReal.ofReal_lt_top)⟩
  have h := (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr i
  let u := h.toLp f
  have eq : (u : S × ℝ → ℝ) =ᵐ[B.reference.law] f := h.coeFn_toLp
  refine ⟨u,(Lp.coeFn_nonneg u).mp ?_,Real.le_sqrt_of_sq_le ?_,eq⟩
  · filter_upwards [eq] with z hz
    rw [hz]
    exact mul_nonneg (envelope_pos _).le (p _)
  · rw [← ofReal_integral_eq_lintegral_ofReal i sq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at l
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) l
    filter_upwards [eq] with z hz
    rw [Real.inner_apply,hz,pow_two]

end BoundaryFrame

end Matheron.Surface
