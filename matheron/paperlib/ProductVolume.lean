import ProductCoordinates

open Set Metric MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.ProductCoordinates

variable {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} {e : E ≃ₗ[ℝ] (X × Y)} {A : Set X} {B : Set Y} {s t : X × Y}

private theorem volume_involution (f : E ≃ₗ[ℝ] E) (inv : Function.Involutive f) (S : Set E) :
    volume (f ⁻¹' S) = volume S := by
  have sq : f.toLinearMap.comp f.toLinearMap = LinearMap.id := LinearMap.ext inv
  have det : LinearMap.det f.toLinearMap ^ 2 = 1 := by
    rw [pow_two,← LinearMap.det_comp,sq,LinearMap.det_id]
  have abs : |LinearMap.det f.toLinearMap| = 1 := by
    rcases sq_eq_one_iff.mp det with h|h <;> simp [h]
  have rev : f.symm = f := by
    apply LinearEquiv.ext
    intro x
    exact f.injective ((f.apply_symm_apply x).trans (inv x).symm)
  rw [volume.addHaar_preimage_linearEquiv,rev,abs,ENNReal.ofReal_one,one_mul]

/-- Reflection of just the second factor maps overlaps by a
volume-preserving affine involution in the original coordinates. -/
theorem equal (p : ProductCoordinates K L e A B s t) : covariogram K = covariogram L := by
  let R : (X × Y) ≃ₗ[ℝ] (X × Y) :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℝ X) (LinearEquiv.neg ℝ)
  let f := (e.trans R).trans e.symm
  have ef (y : E) : e (f y) = ((e y).1,-(e y).2) := e.apply_symm_apply _
  have inv : Function.Involutive f := by
    intro y
    apply e.injective
    rw [ef,ef]
    simp
  funext x
  let w := e.symm (s.1 - t.1,s.2 + t.2 + (e x).2)
  have changeSet : overlap L x = f ⁻¹' ((fun y => y+w) ⁻¹' overlap K x) := by
    ext y
    simp only [mem_preimage,overlap,mem_ofPred_eq,p.first,p.second,map_sub,map_add,ef,w,
      e.apply_symm_apply,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
    rw [show (e y).1 + (s.1 - t.1) - s.1 = (e y).1 - t.1 by abel,
      show (e y).1 + (s.1 - t.1) - (e x).1 - s.1 = (e y).1 - (e x).1 - t.1 by abel,
      show -(e y).2 + (s.2 + t.2 + (e x).2) - s.2 = t.2 - ((e y).2 - (e x).2) by abel,
      show -(e y).2 + (s.2 + t.2 + (e x).2) - (e x).2 - s.2 = t.2 - (e y).2 by abel]
    tauto
  rw [covariogram,covariogram,changeSet,volume_involution f inv,measure_preimage_add_right]

end Matheron.ProductCoordinates
