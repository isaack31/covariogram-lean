import StripCylinder
import RadialSurface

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


variable {hK : Body K}

namespace BoundaryFrame
variable (B : BoundaryFrame hK)

def dir (u : S) : V := B.normal u

theorem measurable_dir : Measurable B.dir := measurable_subtype_coe.comp B.meas

theorem dir_unit (u : S) : ‖B.dir u‖ = 1 := by
  simp [dir]

theorem bounded_test {μ : Measure S} [IsFiniteMeasure μ] {g : V → ℝ} (hg : Continuous g) :
    Integrable (fun u => g (B.dir u)) μ := by
  obtain ⟨R,r⟩ := (isCompact_sphere (0:V) 1).exists_bound_of_continuousOn hg.continuousOn
  exact (integrable_const R).mono' (hg.measurable.comp B.measurable_dir).aestronglyMeasurable
    (.of_forall fun u => r _ (B.normal u).property)

theorem weighted_integrable {g : V → ℝ} (hg : Continuous g) (f : C(S,ℝ)) :
    Integrable (fun u => f u * g (B.dir u)) B.law := by
  obtain ⟨R,r⟩ := (isCompact_sphere (0:V) 1).exists_bound_of_continuousOn hg.continuousOn
  have int : Integrable f B.law :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (int.norm.mul_const R).mono'
    (int.1.mul (B.bounded_test hg).1)
    (.of_forall fun u => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (r _ (B.normal u).property) (norm_nonneg _)))

def side (μ : Measure S) [IsFiniteMeasure μ] : Shell n where
  law := μ.map B.dir + μ.map (fun u => -B.dir u)
  finite := by infer_instance
  unit := by
    refine ae_add_measure_iff.mpr ⟨?_,?_⟩
    · rw [ae_map_iff B.measurable_dir.aemeasurable (by measurability)]
      exact .of_forall B.dir_unit
    · rw [ae_map_iff (show Measurable (fun u => -B.dir u) from B.measurable_dir.neg).aemeasurable (by measurability)]
      exact .of_forall fun u => (norm_neg _).trans (B.dir_unit u)
  even := by
    rw [Measure.map_add _ _ measurable_neg, Measure.map_map measurable_neg B.measurable_dir,
      Measure.map_map measurable_neg (show Measurable (fun u => -B.dir u) from B.measurable_dir.neg), add_comm]
    simp [Function.comp_def]

theorem side_test (μ : Measure S) [IsFiniteMeasure μ] {g : V → ℝ}
    (c : Continuous g) (e : ∀ u, g (-u) = g u) :
    (∫ x, g x ∂(B.side μ).law) = 2 * ∫ u, g (B.dir u) ∂μ := by
  have a : Integrable g (μ.map B.dir) :=
    (integrable_map_measure c.aestronglyMeasurable B.measurable_dir.aemeasurable).mpr
      (B.bounded_test c)
  have b : Integrable g (μ.map (fun u => -B.dir u)) :=
    (integrable_map_measure c.aestronglyMeasurable (show Measurable (fun u => -B.dir u) from B.measurable_dir.neg).aemeasurable).mpr
      (B.bounded_test (c.comp continuous_neg))
  change (∫ x, g x ∂(μ.map B.dir + μ.map (fun u => -B.dir u))) = _
  rw [integral_add_measure a b, integral_map B.measurable_dir.aemeasurable a.1,
    integral_map (show Measurable (fun u => -B.dir u) from B.measurable_dir.neg).aemeasurable b.1, two_mul]
  simp_rw [e]

def part (f : C(S,ℝ)) : Shell n :=
  let w := fun u => max (f u) 0 / 2
  have cw : Continuous w := by unfold w; fun_prop
  have i : Integrable w B.law :=
    cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let μ := B.law.withDensity (fun u => ENNReal.ofReal (w u))
  let _ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal i.2
  B.side μ

theorem part_test (f : C(S,ℝ)) {g : V → ℝ} (c : Continuous g)
    (e : ∀ u, g (-u) = g u) :
    (∫ x, g x ∂(B.part f).law) = ∫ u, max (f u) 0 * g (B.dir u) ∂B.law := by
  let w := fun u => max (f u) 0 / 2
  have cw : Continuous w := by unfold w; fun_prop
  have i : Integrable w B.law :=
    cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let μ := B.law.withDensity (fun u => ENNReal.ofReal (w u))
  let _ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal i.2
  change (∫ x, g x ∂(B.side μ).law) = _
  rw [B.side_test μ c e]
  unfold μ w
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem signed_test (f : C(S,ℝ)) {g : V → ℝ} (c : Continuous g)
    (e : ∀ u, g (-u) = g u) :
    (∫ x, g x ∂(B.part f).law) - (∫ x, g x ∂(B.part (-f)).law) =
      ∫ u, f u * g (B.dir u) ∂B.law := by
  rw [B.part_test f c e, B.part_test (-f) c e]
  erw [← integral_sub
    (B.weighted_integrable c ⟨fun u => max (f u) 0, by fun_prop⟩)
    (B.weighted_integrable c ⟨fun u => max ((-f) u) 0, by fun_prop⟩)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [ContinuousMap.neg_apply, ← sub_mul]
  rcases le_total 0 (f u) with h|h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

end BoundaryFrame

end Matheron.Surface
