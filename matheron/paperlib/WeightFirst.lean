import ShiftDistance

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Weighted

/-- Pair opposite shifts before taking any limit. A constant change of
weight converts both first moments to Laplace transforms. -/
theorem first (hK : Body K) (h : ShiftFamily K A B p) (x w : E) :
    2 * laplace K x ≤ (∫ y in K, Tilt x y * p w y) + (∫ y in K, Tilt x y * p (-w) y) := by
  let c := B (x-w) - B (x+w)
  have e : (∫ y in K, Tilt x y * p w y) = Real.exp c * laplace K (x+w) := by
    rw [h.first, h.laplace_eq hK, ← Real.exp_add]
    congr 1; unfold c; ring
  have d : (∫ y in K, Tilt x y * p (-w) y) = Real.exp (-c) * laplace K (x-w) := by
    rw [h.first, h.laplace_eq hK, ← Real.exp_add, ← sub_eq_add_neg, sub_neg_eq_add]
    congr 1; unfold c; ring
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  have i (v : E) := (tilt_memLp hK v).integrable (by norm_num)
  rw [e,d]
  change 2 * (∫ y in K, Tilt x y) ≤ Real.exp c * (∫ y in K, Tilt (x+w) y) +
    Real.exp (-c) * ∫ y in K, Tilt (x-w) y
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((i _).const_mul _) ((i _).const_mul _)]
  refine integral_mono ((i _).const_mul _) (((i _).const_mul _).add ((i _).const_mul _)) ?_
  intro y
  change 2 * Tilt x y ≤ Real.exp c * Tilt (x+w) y + Real.exp (-c) * Tilt (x-w) y
  have b : 2 ≤ Real.exp (c + ⟪w,y⟫) + Real.exp (-(c + ⟪w,y⟫)) := by
    linarith only [Real.add_one_le_exp (c + ⟪w,y⟫),Real.add_one_le_exp (-(c + ⟪w,y⟫))]
  refine (mul_le_mul_of_nonneg_right b (Real.exp_pos ⟪x,y⟫).le).trans_eq ?_
  simp only [Tilt, inner_add_left, inner_sub_left, add_mul, ← Real.exp_add]
  congr 2 <;> ring

end Weighted

end Matheron
