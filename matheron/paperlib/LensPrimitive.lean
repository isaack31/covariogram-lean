import LensJump
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : ℝ → E →L[ℝ] ℝ} {F : ℝ → E}

def cutTail (U : ℝ → E →L[ℝ] ℝ) (s : ℝ) : E →L[ℝ] ℝ := ∫ y in Ioi s, U y

private theorem tailFTC {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {u : ℝ → Y} (cu : Continuous u) (iu : Integrable u) (s : ℝ) :
    HasDerivAt (fun x => ∫ y in Ioi x, u y) (-u s) s := by
  have eq : (fun x => ∫ y in Ioi x, u y) =
      fun x => (∫ y in Ioi (0:ℝ), u y) - ∫ y in (0:ℝ)..x, u y := by
    funext x
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' iu.integrableOn iu.integrableOn,sub_sub_cancel]
  rw [eq]
  have dg := intervalIntegral.integral_hasDerivAt_right
    (cu.intervalIntegrable (μ := volume) 0 s)
    (cu.stronglyMeasurableAtFilter volume (𝓝 s)) cu.continuousAt
  exact dg.const_sub _

theorem cutTail_derivative (cu : Continuous U) (iu : Integrable U) (s : ℝ) :
    HasDerivAt (cutTail U) (-U s) s := tailFTC cu iu s

theorem cutPair_integrable (cu : Continuous U) {C : ℝ} (bd : ∀ s, ‖U s‖ ≤ C)
    (iF : Integrable F) (d : ℝ) : Integrable (fun t => U (t+d) (F t)) := by
  have ev : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have u : Continuous (fun t => U (t+d)) := cu.comp (continuous_id.add continuous_const)
  apply (iF.norm.const_mul C).mono'
  · exact ev.comp_aestronglyMeasurable
      (u.aestronglyMeasurable.prodMk iF.aestronglyMeasurable)
  · exact Eventually.of_forall (fun t => ((U (t+d)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (bd _) (norm_nonneg _)))

theorem cutTail_pair (cu : Continuous U) (iu : Integrable U) (s d : ℝ) (v : E) :
    HasDerivAt (fun x => cutTail U (s+x) v) (-(U (s+d) v)) d := by
  have a : HasDerivAt (fun x => s+x) 1 d := (hasDerivAt_id' d).const_add s
  have b : HasDerivAt (fun x => cutTail U (s+x)) (-U (s+d)) d := by
    simpa [Function.comp_def] using (cutTail_derivative cu iu (s+d)).scomp d a
  simpa using b.clm_apply (hasDerivAt_const d v)

/-- Differentiation moves from the translated continuous data to the
primitive of the kernel. Only integrability of its density is needed. -/
theorem cutTail_integral (cu : Continuous U) (iu : Integrable U)
    {C : ℝ} (bd : ∀ s, ‖U s‖ ≤ C) (iF : Integrable F) (d : ℝ) :
    HasDerivAt (cutPair (cutTail U) F) (-cutPair U F d) d := by
  have ct : Continuous (cutTail U) := continuous_iff_continuousAt.mpr
    (fun s => (cutTail_derivative cu iu s).continuousAt)
  have tailbd (x : ℝ) : ‖cutTail U x‖ ≤ ∫ y, ‖U y‖ := by
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral iu.norm (Eventually.of_forall (fun y => norm_nonneg _)))
  let P (x t : ℝ) := cutTail U (t+x) (F t)
  let Q (x t : ℝ) := -(U (t+x) (F t))
  have ip (x : ℝ) : Integrable (P x) := cutPair_integrable ct tailbd iF x
  have iq : Integrable (Q d) := (cutPair_integrable cu bd iF d).neg
  have bound : ∀ᵐ t : ℝ, ∀ x ∈ (univ : Set ℝ), ‖Q x t‖ ≤ C * ‖F t‖ := by
    refine Eventually.of_forall fun t x _ => ?_
    unfold Q
    rw [norm_neg]
    exact ((U (t+x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bd _) (norm_nonneg _))
  have result := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := P) (F' := Q) (x₀ := d) (s := univ) univ_mem
    (Eventually.of_forall fun x => (ip x).aestronglyMeasurable) (ip d)
    iq.aestronglyMeasurable bound (iF.norm.const_mul C)
    (Eventually.of_forall fun t x _ => cutTail_pair cu iu t x (F t))).2
  unfold cutPair
  simpa only [P,Q,integral_neg] using! result

end Matheron.Fibre.Modes.Horizontal
