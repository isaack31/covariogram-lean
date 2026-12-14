import Minkowski
import PaperLib.Geometry.Convex.MixedVolume.CosineTransform

open MeasureTheory Set Metric ConvexBody
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Surface
variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1

/-! Recover the even part of the surface measure before any assumption
about factors or boundary limits. We use the right derivative at zero,
Cauchy's projection formula and injectivity on even measures. -/

private theorem shifted_overlap (K : Set V) (x : V) : K ∩ (x +ᵥ K) = overlap K x := by
  ext y
  rw [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, ← sub_eq_neg_add]
  rfl

theorem projArea_of_covariogram (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (v : V) :
    (body hK).projArea v = (body hL).projArea v := by
  have deriv {A : Set V} (h : Body A) :
      HasDerivWithinAt (fun t : ℝ => (covariogram A (t • v)).toReal)
        (-(body h).projArea v) (Ici 0) 0 := by
    have d := (body h).hasDerivWithinAt_volume_real_inter_vadd h.full v
    simp_rw [shifted_overlap] at d
    exact d
  have left := deriv hK
  rw [eq] at left
  have hu := uniqueDiffWithinAt_Ici (0 : ℝ)
  exact neg_injective ((left.derivWithin hu).symm.trans ((deriv hL).derivWithin hu))

def symmMeasure (μ : Measure S) : Measure S := μ + μ.map (fun x => -x)

private instance (μ : Measure S) [IsFiniteMeasure μ] : IsFiniteMeasure (symmMeasure μ) := by
  unfold symmMeasure
  infer_instance

private theorem invariant (μ : Measure S) :
    Measure.map (fun x : S => -x) (symmMeasure μ) = symmMeasure μ := by
  rw [symmMeasure, Measure.map_add _ _ continuous_neg.measurable,
    Measure.map_map continuous_neg.measurable continuous_neg.measurable]
  simp [add_comm]

private theorem integral_symm (μ : Measure S) [IsFiniteMeasure μ] (f : S → ℝ)
    (hf : Continuous f) (even : ∀ u, f (-u) = f u) :
    ∫ u, f u ∂symmMeasure μ = 2 * ∫ u, f u ∂μ := by
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  rw [symmMeasure, integral_add_measure (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), integral_map continuous_neg.aemeasurable
      hf.aestronglyMeasurable, two_mul]
  simp_rw [even]

theorem symm_area_of_covariogram (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) :
    symmMeasure (areaMeasure (n - 1) (body hK)) =
      symmMeasure (areaMeasure (n - 1) (body hL)) := by
  apply MeasureTheory.eq_of_map_neg_eq_of_forall_integral_abs_inner_eq (invariant _) (invariant _)
  intro v
  let f : S → ℝ := fun u => |⟪v.val, u.val⟫|
  have cont : Continuous f := (continuous_const.inner continuous_subtype_val).abs
  have even (u : S) : f (-u) = f u := by
    simp only [f, coe_neg_sphere, inner_neg_right, abs_neg]
  rw [integral_symm _ f cont even, integral_symm _ f cont even]
  unfold f
  rw [← two_mul_projArea_eq_integral_abs_inner_areaMeasure,
      ← two_mul_projArea_eq_integral_abs_inner_areaMeasure, projArea_of_covariogram hK hL eq]

/-- Equality of covariograms suffices for every continuous even test,
including functions that are even only on the unit sphere. -/
theorem evenTests_of_covariogram (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) :
    EvenTests (surface (body hK)) (surface (body hL)) := by
  intro f hf
  rw [areaTest_surface, areaTest_surface]
  have even (u : S) : f (-u).val = f u.val := by
    rw [coe_neg_sphere]
    exact hf _ (mem_sphere_zero_iff_norm.mp u.property)
  have both := integral_symm (areaMeasure (n - 1) (body hK)) (fun u => f u.val)
    (f.continuous.comp continuous_subtype_val) even
  rw [symm_area_of_covariogram hK hL eq, integral_symm _
    (fun u => f u.val) (f.continuous.comp continuous_subtype_val) even] at both
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) both.symm

end Matheron.Surface
