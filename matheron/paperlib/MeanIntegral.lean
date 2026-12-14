import MeanSupport

open Set Metric MeasureTheory ConvexBody
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Mean.Sheets
open Fibre.Modes
local notation "S" => sphere (0 : Plane) 1
variable (A : Sheets)

private theorem formula (F T : Figure) : mixed T F =
    (↑(2 : ℕ) : ℝ)⁻¹ * ∫ u : S, T.innerSupportFun u.val ∂areaMeasure 1 F := by
  rw [swap]
  exact mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (by decide : 1 ≤ 2) le_rfl F T

/-- Mixed area commutes with the normalized Minkowski integral. -/
theorem mixed_integral (F : Figure) :
    IntegrableOn (fun x => mixed (A.g x) F) A.D ∧
    (∫ x in A.D, mixed (A.g x) F) = volume.real A.D * mixed A.mean F := by
  let : IsFiniteMeasure (volume.restrict A.D) := ⟨by simpa using A.k.measure_lt_top⟩
  let f := fun (u : S) (x : Base) => (A.g x).innerSupportFun u.val
  let μ := areaMeasure 1 F
  have m : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x => (support_continuous (A.g x)).comp continuous_subtype_val)
      (fun u => A.measurable u.val)
  obtain ⟨R,_,b⟩ := A.bound
  have i : Integrable (Function.uncurry f) (μ.prod (volume.restrict A.D)) := by
    refine Integrable.of_bound m.aestronglyMeasurable R ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem A.k.measurableSet)]
      with p hp
    have hu : ‖p.1.val‖ = 1 := by simp
    change ‖(A.g p.2).innerSupportFun p.1.val‖ ≤ R
    simpa only [hu,mul_one] using b p.2 hp p.1.val
  simp only [formula F]
  refine ⟨i.integral_prod_right.const_mul _,?_⟩
  have h (u : S) : ∫ x in A.D, f u x = volume.real A.D * A.mean.innerSupportFun u.val := by
    rw [support,meanSupport,← mul_assoc,mul_inv_cancel₀ A.pos.ne',one_mul]
  rw [integral_const_mul,← integral_integral_swap (f := f) i]
  simp_rw [h]
  rw [integral_const_mul]
  ring

theorem defect_integral (F : Figure) :
    IntegrableOn (fun x => defect (A.g x) F) A.D ∧
    (∫ x in A.D, defect (A.g x) F) = volume.real A.D * defect A.mean F := by
  obtain ⟨i,h⟩ := A.mixed_integral F
  obtain ⟨j,l⟩ := A.mixed_integral (-F)
  exact ⟨i.sub j,by simp only [defect,integral_sub i j,h,l,mul_sub]⟩

end Matheron.Mean.Sheets
