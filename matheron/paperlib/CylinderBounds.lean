import FubiniChords
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/- Rectangles in tangential and inward coordinates. All sets may be
arbitrary, including the orthogonal projection of the contact set. -/
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X

/-- Negative heights give an empty strip and zero on both sides. -/
theorem normal_cylinder_volume (b : Axes) (p : X) (I : Set ℝ) (a h : ℝ) :
    volume ((fun y : X => (⟪b 0,y-p⟫,⟪b 1,p-y⟫)) ⁻¹' (I ×ˢ Icc a (a+h))) =
      volume I * ENNReal.ofReal h := by
  obtain ⟨c,mp,coord⟩ : ∃ c : X ≃ᵐ ℝ × ℝ, MeasurePreserving c ∧
      ∀ y, c y = (⟪b 0,y⟫,⟪b 1,y⟫) := by
    have hb : MeasurePreserving b.repr.toMeasurableEquiv := b.repr.measurePreserving
    have m := (hb.trans (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 2))).trans (volume_preserving_finTwoArrow ℝ)
    refine ⟨_,m,fun y => ?_⟩
    change ((b.repr y) 0,(b.repr y) 1) = _
    rw [b.repr_apply_apply,b.repr_apply_apply]
  have pre : (fun y : X => (⟪b 0,y-p⟫,⟪b 1,p-y⟫)) ⁻¹' (I ×ˢ Icc a (a+h)) =
      (fun y : X => y + -p) ⁻¹' (c ⁻¹' (I ×ˢ Icc (-(a+h)) (-a))) := by
    ext y
    simp only [mem_preimage,coord,mem_prod,mem_Icc,← sub_eq_add_neg]
    rw [← neg_sub y p,inner_neg_right]
    exact and_congr_right fun _ => by
      constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith
  rw [pre,measure_preimage_add_right,mp.measure_preimage_equiv,Measure.volume_eq_prod,
    Measure.prod_prod,Real.volume_Icc,show -a - -(a+h) = h by ring]

/-- A set of contacts controlling the tangential coordinate need not
be measurable. Its Hausdorff length bounds the projected outer measure. -/
theorem projected_cylinder_le (b : Axes) (p : X) {U S : Set X} {h : ℝ}
    (lift : ∀ y ∈ U, ∃ z ∈ S, ⟪b 0,z-p⟫ = ⟪b 0,y-p⟫)
    (depth : ∀ y ∈ U, ⟪b 1,p-y⟫ ∈ Icc 0 h) :
    volume U ≤ μH[1] S * ENNReal.ofReal h := by
  let f (y : X) := ⟪b 0,y-p⟫
  have lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]
    simp only [f,NNReal.coe_one,one_mul,← inner_sub_right,
      sub_sub_sub_cancel_right,dist_eq_norm]
    exact (abs_real_inner_le_norm (b 0) (x-y)).trans_eq (by rw [b.norm_eq_one,one_mul])
  have length : volume (f '' S) ≤ μH[1] S := by
    simpa only [hausdorffMeasure_real,ENNReal.rpow_one,ENNReal.coe_one,one_mul]
      using lip.hausdorffMeasure_image_le (d := 1) zero_le_one S
  have sub : U ⊆ (fun y : X => (⟪b 0,y-p⟫,⟪b 1,p-y⟫)) ⁻¹' ((f '' S) ×ˢ Icc 0 h) :=
    fun y hy => ⟨lift y hy,depth y hy⟩
  have vol := normal_cylinder_volume b p (f '' S) 0 h
  rw [zero_add] at vol
  exact (measure_mono sub).trans (vol.trans_le (mul_le_mul_of_nonneg_right length bot_le))

end Matheron.Contact.Facet
