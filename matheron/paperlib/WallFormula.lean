import WallVariation

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Mean Surface
open Boundary

variable {H : Set Four} (h : Body H) (e : Four ≃ₗ[ℝ] Product)
    {q : Body (base (e '' H))} (D : BoundaryFrame q)

/-- Geometric projection formula with no Jacobian hypothesis. -/
theorem signed_derivative (a : Confined h (proj e)) :
    HasDerivWithinAt (fun t => volume.real (blend (e '' H) t))
      (∫ v, fibre (e '' H) (D.point v) * skew (body q) (D.dir v) ∂D.law) (Ioi 0) 0 := by
  let : (volume : Measure Product).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨d,pos,j⟩ := Frame.affine_volume e 0
  have jac {A : Set Four} (k : IsCompact A) : volume.real A = d * volume.real (e '' A) := by
    simpa only [sub_zero] using j k
  obtain ⟨B⟩ := boundary_frame (by decide : 1 ≤ 4) h
  have x := (blend_deriv (by decide) h).div_const d
  rw [flux B e D jac a,mul_div_cancel_left₀ _ pos.ne'] at x
  have v (t : ℝ) : volume.real (blend H t) / d = volume.real (blend (e '' H) t) := by
    unfold blend
    rw [jac ((h.compact.smul (1-t)).add (h.compact.neg.smul t)),mul_div_cancel_left₀ _ pos.ne',
      image_add,image_smul_comm _ _ _ (map_smul _ _),
      image_smul_comm _ _ _ (map_smul _ _),image_neg]
  exact x.congr (fun t _ => (v t).symm) (v 0).symm

def variation (J : Set Product) (c t : ℝ) :=
  volume.real (blend J t) - c * volume.real (blend (base J) t)

def boundaryIntegral {J : Set Product} {b : Body (base J)} (R : BoundaryFrame b) (c : ℝ) :=
  ∫ v, (fibre J (R.point v) - c) * skew (body b) (R.dir v) ∂R.law

/-- The area-weighted boundary test is exactly the derivative of
the volume left over after removing the constant layers. -/
theorem excess_derivative (a : Confined h (proj e)) (c : ℝ) :
    HasDerivWithinAt (variation (e '' H) c) (boundaryIntegral D c) (Ioi 0) 0 := by
  have x := (signed_derivative h e D a).sub ((blend_deriv (by decide) q).const_mul c)
  have i : Integrable (fun v => fibre (e '' H) (D.point v) * skew (body q) (D.dir v)) D.law := by
    simpa only [skew,supportTest,ContinuousMap.sub_apply,ContinuousMap.coe_mk,Pi.sub_apply,mul_sub]
      using! (weight_int e D h.compact (-body q)).sub (weight_int e D h.compact (body q))
  rw [read_area D,← integral_const_mul,← integral_sub i
    ((D.bounded_test (skew (body q)).continuous).const_mul c)] at x
  simp_rw [← sub_mul] at x
  exact x

end Matheron.Wall
