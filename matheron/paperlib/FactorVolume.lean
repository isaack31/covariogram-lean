import SixFrontier
import LowDimension

open Set MeasureTheory MeasureTheory.Measure Module
open scoped Pointwise ENNReal NNReal
noncomputable section
namespace Matheron
namespace Factor

variable {E X Y : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]

theorem positive (hK : Body K) : 0 < (volume K).toReal :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hK.full).trans_le
    (measure_mono interior_subset)).ne' hK.compact.measure_lt_top.ne

private theorem total (hK : Body K) :
    (∫ x, (covariogram K x).toReal) = (volume K).toReal * (volume K).toReal := by
  simpa [Measure.real] using hK.transform_product (fun _ => (1:ℝ)) continuous_const (by simp)

private theorem finite (hK : Body K) (x) : covariogram K x ≠ ∞ :=
  (lt_of_le_of_lt (measure_mono (show overlap K x ⊆ K from fun _ h => h.1))
    hK.compact.measure_lt_top).ne

/-- A positive scalar ambiguity in a covariogram is illusory. Use
both its value at zero and its integral to recover the scale. -/
theorem proportional (hK : Body K) (hL : Body L) {c d : ℝ} (hc : 0 < c)
    (eq : ∀ x, (covariogram K x).toReal * c = (covariogram L x).toReal * d) :
    covariogram K = covariogram L := by
  have h := eq 0
  rw [covariogram_zero,covariogram_zero] at h
  have i := integral_congr_ae (μ := volume) (Filter.Eventually.of_forall eq)
  rw [integral_mul_const,integral_mul_const,total hK,total hL,mul_assoc,mul_assoc,h] at i
  have pos := mul_pos (positive hK) hc
  rw [h] at pos
  have v := mul_right_cancel₀ pos.ne' i
  rw [v] at h
  have cd := mul_left_cancel₀ (positive hL).ne' h
  subst d
  funext x
  exact (ENNReal.toReal_eq_toReal_iff' (finite hK x) (finite hL x)).mp
    (mul_right_cancel₀ hc.ne' (eq x))

private theorem change_chart (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (e : E ≃ₗ[ℝ] (X × Y)) (p : X × Y) :
    volume (overlap (e '' K) p) = volume (overlap (e '' L) p) := by
  let : (volume : Measure (X × Y)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let f := e.toContinuousLinearEquiv
  let μ := (volume : Measure E).map f
  let : μ.IsAddHaarMeasure := f.isAddHaarMeasure_map volume
  let a := μ.addHaarScalarFactor volume
  have hp : (0 : ℝ≥0) < a := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have aux {M : Set E} (hm : Body M) :
      covariogram M (e.symm p) = (a:ℝ≥0∞) * volume (overlap (e '' M) p) := by
    have cl := (hm.compact.image f.continuous).isClosed
    have m : MeasurableSet (overlap (e '' M) p) :=
      (cl.inter (cl.preimage (continuous_id.sub continuous_const))).measurableSet
    have pre : f ⁻¹' overlap (e '' M) p = overlap M (e.symm p) := by
      ext z
      change e z ∈ e '' M ∧ e z - p ∈ e '' M ↔ _
      rw [e.image_eq_preimage_symm]
      simp [overlap]
    have w := Measure.map_apply (μ := volume) f.continuous.measurable m
    rw [pre,show (volume : Measure E).map f = a • (volume : Measure (X × Y)) from
      isAddLeftInvariant_eq_smul μ volume] at w
    exact w.symm
  apply (ENNReal.mul_right_inj (a := (a:ℝ≥0∞)) (by exact_mod_cast hp.ne') ENNReal.coe_ne_top).mp
  rw [← aux hK,← aux hL,eq]

theorem covariograms {A C : Set X} {B D : Set Y}
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (e : E ≃ₗ[ℝ] (X × Y)) (k : e '' K = A ×ˢ B) (l : e '' L = C ×ˢ D)
    (a : Body A) (b : Body B) (c : Body C) (d : Body D) :
    covariogram A = covariogram C ∧ covariogram B = covariogram D := by
  have mul (x : X) (y : Y) : (covariogram A x).toReal * (covariogram B y).toReal =
      (covariogram C x).toReal * (covariogram D y).toReal := by
    have prod (M : Set X) (N : Set Y) :
        overlap (M ×ˢ N) (x,y) = overlap M x ×ˢ overlap N y := by
      ext z
      simp only [overlap,mem_ofPred_eq,mem_prod,Prod.fst_sub,Prod.snd_sub]
      tauto
    have h := change_chart hK hL eq e (x,y)
    rw [k,l,prod,prod,volume_eq_prod,Measure.prod_prod,Measure.prod_prod] at h
    simpa only [covariogram,ENNReal.toReal_mul] using congrArg ENNReal.toReal h
  constructor
  · apply proportional a c (d := (volume D).toReal) (positive b)
    intro x
    simpa only [covariogram_zero] using mul x 0
  · apply proportional b d (d := (volume C).toReal) (positive a)
    intro y
    simpa only [covariogram_zero,mul_comm] using mul 0 y

end Factor
end Matheron
