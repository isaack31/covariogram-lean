import Layers

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}


/-- Linear strip growth bounds the integral of a decreasing kernel by
its Lebesgue mass. Superlevel sets are initial intervals. -/
theorem kernel_bound {α : Type} [MeasurableSpace α] {μ : Measure (α × ℝ)}
    (valid : ∀ᵐ p ∂μ, 0 < p.2) {B : ℝ≥0∞} (hB : B < ∞)
    (bd : ∀ T, 0 ≤ T → μ {p | p.2 < T} ≤ B * ENNReal.ofReal T) {f : ℝ → ℝ}
    (c : Continuous f) (pos : ∀ t, 0 ≤ f t) (dec : Antitone f) :
    (∫⁻ p, ENNReal.ofReal (f p.2) ∂μ) ≤
      (B+1) * ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (f s) := by
  let ν := volume.restrict (Ioi (0:ℝ))
  have fin : B + 1 < ∞ := ENNReal.add_lt_top.mpr ⟨hB,ENNReal.one_lt_top⟩
  have nn : 0 ≤ᵐ[ν] f := .of_forall pos
  have up : 0 ≤ᵐ[μ] (fun p => f p.2) := .of_forall fun p => pos _
  rw [lintegral_eq_lintegral_meas_lt _ nn c.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ up (c.measurable.comp measurable_snd).aemeasurable,
    ← lintegral_const_mul' _ _ fin.ne]
  apply lintegral_mono
  intro t
  let L := ν {s | t < f s}
  by_cases ht : L = ∞
  · have nz : B + 1 ≠ 0 := by simp
    change _ ≤ (B+1)*L
    rw [ht, ENNReal.mul_top nz]
    exact le_top
  have sub : μ {p | t < f p.2} ≤ μ {p | p.2 < L.toReal} := by
    apply measure_mono_ae
    filter_upwards [valid] with p hp
    intro hy
    have e : ∀ᶠ s in 𝓝[>] p.2, t < f s :=
      eventually_nhdsWithin_of_eventually_nhds (c.continuousAt.eventually (eventually_gt_nhds hy))
    obtain ⟨s,hs,hs'⟩ := (e.and self_mem_nhdsWithin).exists
    have gt : p.2 < s := hs'
    have low : ENNReal.ofReal s ≤ L := by
      have g : ν (Iio s) = ENNReal.ofReal s := by
        unfold ν
        rw [Measure.restrict_apply measurableSet_Iio, inter_comm,
          Ioi_inter_Iio, Real.volume_Ioo, sub_zero]
      rw [← g]
      exact measure_mono fun y hy' => lt_of_lt_of_le hs (dec (le_of_lt hy'))
    have l := ENNReal.toReal_mono ht low
    rw [ENNReal.toReal_ofReal (hp.trans gt).le] at l
    exact gt.trans_le l
  have upper := sub.trans (bd _ ENNReal.toReal_nonneg)
  rw [ENNReal.ofReal_toReal ht] at upper
  exact upper.trans (mul_le_mul_of_nonneg_right le_self_add bot_le)

theorem strip_kernel {μ : Measure P} (h : Strip μ) {f : ℝ → ℝ}
    (c : Continuous f) (pos : ∀ t, 0 ≤ f t) (dec : Antitone f)
    (hi : Integrable f (volume.restrict (Ioi (0:ℝ)))) :
    Integrable (fun p => f p.2) μ := by
  obtain ⟨B,hB,bd⟩ := h.bound
  have up : 0 ≤ᵐ[μ] (fun p => f p.2) := .of_forall fun p => pos _
  refine ⟨(c.comp continuous_snd).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal up).mpr ?_⟩
  exact lt_of_le_of_lt (kernel_bound (h.valid.mono fun _ e => e.2) hB bd c pos dec)
    (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hB,ENNReal.one_lt_top⟩)
      ((hasFiniteIntegral_iff_ofReal (.of_forall pos)).mp hi.2))

theorem kernel_regular {b : ℝ → ℝ} (cb : Continuous b) (pos : ∀ x, 0 ≤ b x)
    (hm : 0 < ∫ r in (0:ℝ)..1, b r) : Continuous (depthKernel b) ∧
    (∀ s, 0 ≤ depthKernel b s) ∧ Antitone (depthKernel b) ∧
    Integrable (depthKernel b) (volume.restrict (Ioi (0:ℝ))) := by
  let g := fun s r : ℝ => b r * (r * Real.exp (-r*s))
  have cg (s : ℝ) : Continuous (g s) := by unfold g; fun_prop
  refine ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := g) (by unfold g Function.uncurry; fun_prop) 0 1, fun s => ?_, ?_, ?_⟩
  · exact intervalIntegral.integral_nonneg zero_le_one fun r hr =>
      mul_nonneg (pos _) (mul_nonneg hr.1 (Real.exp_pos _).le)
  · intro s t hst
    apply intervalIntegral.integral_mono_on zero_le_one
      ((cg t).intervalIntegrable _ _) ((cg s).intervalIntegrable _ _)
    intro r hr
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr hr.1))) hr.1) (pos _)
  · by_contra bad
    exact hm.ne' ((depth_mass cb).symm.trans (integral_undef bad))

theorem depth_regular (b : Cutoff) : Continuous (depthKernel b) ∧
    (∀ s, 0 ≤ depthKernel b s) ∧ Antitone (depthKernel b) ∧
    Integrable (depthKernel b) (volume.restrict (Ioi (0:ℝ))) := by
  apply kernel_regular b.continuous (fun _ => b.nonneg)
  refine intervalIntegral.integral_pos zero_lt_one b.continuous.continuousOn
    (fun _ _ => b.nonneg) ⟨1/2, by norm_num, ?_⟩
  rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
  exact zero_lt_one

theorem all_layer_tests (M : LayerTrace n) (b : Cutoff) (ψ : C(V,ℝ)) :
    M.Tests b ψ := by
  obtain ⟨c,h,d,i⟩ := depth_regular b
  intro j
  have u : Continuous (fun x : V => ψ x * x j) := by fun_prop
  obtain ⟨B,bound⟩ := (isCompact_sphere (0:V) 1).exists_bound_of_continuousOn u.continuousOn
  have one {μ : Measure P} (s : Strip μ) : Integrable (layerTest b ψ j) μ := by
    refine ((strip_kernel s c h d i).norm.mul_const B).mono'
      (show Continuous (layerTest b ψ j) by unfold layerTest; fun_prop).aestronglyMeasurable ?_
    filter_upwards [s.valid] with p hp
    rw [layerTest,mul_assoc,norm_mul]
    exact mul_le_mul_of_nonneg_left (bound p.1 (by simpa using hp.1)) (norm_nonneg _)
  exact ⟨one (M.upper j),one (M.lower j)⟩

end Matheron.Surface
