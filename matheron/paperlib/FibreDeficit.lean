import SectionTrace
import WindowTrace

/-! Continuity in mean of weighted section integrals. The scalar hypothesis
bounds a signed integral, so larger sections can compensate smaller ones. -/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)

variable {K : Set (X × Y)} {M : ℝ} {S : Set Base} {p : Base → X} {g : Y → ℂ}

private theorem pull_sec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (k : IsCompact K) (μ : Measure Base) [IsFiniteMeasure μ]
    (mp : Measurable p) {f : Y → V} (cf : Continuous f) :
    Integrable (fun z => ∫ w in sec4 K (p z), f w) μ := by
  let D := Prod.snd '' K
  let P := {v : Base × Y | (p v.1,v.2) ∈ K}
  have m : MeasurableSet P := k.measurableSet.preimage
    ((mp.comp measurable_fst).prodMk measurable_snd)
  have j : Integrable (D.indicator f) volume :=
    (integrable_indicator_iff (k.image continuous_snd).measurableSet).mpr
      (cf.continuousOn.integrableOn_compact (k.image continuous_snd))
  have h := (j.comp_snd μ).indicator m
  refine h.integral_prod_left.congr (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← integral_indicator (sec4_compact k (p z)).measurableSet]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : (p z,w) ∈ K
  · have hd : w ∈ D := ⟨(p z,w),hw,rfl⟩
    simp [P,sec4,hw,hd]
  · simp [P,sec4,hw]

def fibreWeight (K : Set (X × Y)) (g : Y → ℂ) (p : Base → X) (S : Set Base) :=
  S.indicator (fun z => ∫ w in sec4 K (p z), g w)

def deficit (K : Set (X × Y)) (x : X) (p : Base → X) (M : ℝ) (S : Set Base) :=
  ∫ z in box M ∩ S, volume.real (sec4 K x) - volume.real (sec4 K (p z))

theorem fibreWeight_integrable (k : IsCompact K) (cg : Continuous g) (mp : Measurable p)
    (ms : MeasurableSet S) (M : ℝ) : IntegrableOn (fibreWeight K g p S) (box M) := by
  let : IsFiniteMeasure (volume.restrict (box M)) :=
    isFiniteMeasure_restrict.mpr (compact_box M).measure_lt_top.ne
  exact (pull_sec k (volume.restrict (box M)) mp cg).indicator ms

theorem deficit_integrable (k : IsCompact K) (x : X) (mp : Measurable p) (M : ℝ) (S : Set Base) :
    IntegrableOn (fun z => volume.real (sec4 K x) - volume.real (sec4 K (p z))) (box M ∩ S) := by
  let : IsFiniteMeasure (volume.restrict (box M ∩ S)) := isFiniteMeasure_restrict.mpr
    (measure_lt_top_mono inter_subset_left (compact_box M).measure_lt_top).ne
  have i := pull_sec k (volume.restrict (box M ∩ S)) mp (continuous_const (y := (1:ℝ)))
  simp only [setIntegral_const,smul_eq_mul,mul_one] at i
  exact (integrable_const _).sub i

private theorem mean_gap (k : IsCompact K) (x : X) (cg : Continuous g)
    {B : ℝ} (hB : ∀ z ∈ Prod.snd '' K, ‖g z‖ ≤ B)
    (mp : Measurable p) (ms : MeasurableSet S) {δ : ℝ} (hd : 0 < δ)
    (ex : ∀ z ∈ box M ∩ S, volume.real (sec4 K (p z) \ sec4 K x) ≤ δ) :
    (∫ z in box M, ‖fibreWeight K g p S z - flat S (∫ w in sec4 K x, g w) z‖) ≤
      |B| * (volume.real (box M)*(2*δ) + deficit K x p M S) := by
  let U := box M ∩ S
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
    (measure_lt_top_mono inter_subset_left (compact_box M).measure_lt_top).ne
  let f := fun z => ‖(∫ w in sec4 K (p z), g w) - ∫ w in sec4 K x, g w‖
  let q := fun z => volume.real (sec4 K x) - volume.real (sec4 K (p z))
  have iq : IntegrableOn q U := deficit_integrable k x mp M S
  have ig : IntegrableOn f U := ((pull_sec k (volume.restrict U) mp cg).sub (integrable_const _)).norm
  have eq (z : Base) : ‖fibreWeight K g p S z - flat S (∫ w in sec4 K x, g w) z‖ =
      S.indicator f z := by
    by_cases hz : z ∈ S <;> simp [fibreWeight,flat,f,hz]
  simp_rw [eq,setIntegral_indicator ms]
  calc
    _ ≤ ∫ z in U, |B| * (2*δ + q z) := by
      apply setIntegral_mono_on ig (((integrable_const (2*δ)).add iq).const_mul _)
        ((compact_box M).measurableSet.inter ms)
      intro z hz
      exact (sec4_integral_gap k x (p z) cg hB).trans
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (ex z hz) (by norm_num : (0:ℝ) ≤ 2)) le_rfl) (abs_nonneg _))
    _ ≤ _ := by
      rw [integral_const_mul,integral_add (integrable_const _) iq,setIntegral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_left
          (compact_box M).measure_lt_top.ne) (by positivity)) le_rfl) (abs_nonneg _)

variable {ι : Type*} {l : Filter ι} {P : ι → Base → X} {D : ι → Set Base}

/-- Uniform approach to the contact on each box and one scalar mean
inequality give the weighted limit for every continuous fibre weight. -/
theorem trace_of_deficit (k : IsCompact K) (x : X) (cg : Continuous g)
    (mp : ∀ i, Measurable (P i)) (ms : ∀ i, MeasurableSet (D i))
    (nearby : ∀ M > 0, ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ z ∈ box M ∩ D i, P i z ∈ U)
    (low : ∀ M > 0, ∀ δ > 0, ∀ᶠ i in l, deficit K x (P i) M (D i) ≤ δ) :
    TraceAt l (fun i => fibreWeight K g (P i) (D i)) D (∫ w in sec4 K x, g w) := by
  obtain ⟨B,hB⟩ := (k.image continuous_snd).exists_bound_of_continuousOn cg.continuousOn
  intro M hM
  refine ⟨Eventually.of_forall fun i => fibreWeight_integrable k cg (mp i) (ms i) M,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have sm : ∀ᶠ δ : ℝ in 𝓝[>] 0, |B| * (volume.real (box M)*(2*δ)+δ) < ε := by
    have ct : Continuous (fun δ : ℝ => |B| * (volume.real (box M)*(2*δ)+δ)) := by fun_prop
    exact ct.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hε))
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,pd,e⟩ := (pos.and sm).exists
  have ex := (sec4_excess k x).eventually (gt_mem_nhds pd)
  filter_upwards [nearby M hM _ ex,low M hM δ pd] with i hi hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact (mean_gap k x cg hB (mp i) (ms i) pd (fun z hz => le_of_lt (hi z hz))).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (abs_nonneg _)) e)

end Matheron.Contact.Tangential
