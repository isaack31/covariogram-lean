import Transforms
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! A planar rectangle with independently varying side lengths has
a separated Laplace transform. -/
open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.DoubleTilt.Boxes
local notation "X" => EuclideanSpace ℝ (Fin 2)

private def coord : X ≃L[ℝ] (ℝ × ℝ) :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv

def rect (a b : ℝ) : Set X := coord.symm '' (Icc (-a) a ×ˢ Icc (-b) b)

private theorem coord_image {x : X} {D : Set (ℝ × ℝ)} :
    x ∈ coord.symm '' D ↔ coord x ∈ D := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [coord.apply_symm_apply]
  · exact fun h => ⟨coord x,h,coord.symm_apply_apply _⟩

theorem mem_rect {x : X} {a b : ℝ} :
    x ∈ rect a b ↔ |x 0| ≤ a ∧ |x 1| ≤ b := by
  rw [rect,coord_image,mem_prod,abs_le,abs_le]
  rfl

theorem rect_body {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Body (rect a b) := by
  refine ⟨((convex_Icc _ _).prod (convex_Icc _ _)).linear_image coord.symm.toLinearEquiv.toLinearMap,
    (isCompact_Icc.prod isCompact_Icc).image coord.symm.continuous,?_⟩
  have full : (interior (Icc (-a) a ×ˢ Icc (-b) b)).Nonempty := by
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨(0,0),⟨neg_lt_zero.mpr ha,ha⟩,neg_lt_zero.mpr hb,hb⟩
  exact (full.image coord.symm).mono (coord.symm.isOpenMap.image_interior_subset _)

theorem symmetric (a b : ℝ) : -rect a b = rect a b := by
  ext x
  change -x ∈ rect a b ↔ x ∈ rect a b
  simp [mem_rect]

theorem sides {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (eq : rect a b = rect c d) : a = c ∧ b = d := by
  have sub {p q r s : ℝ} (h : 0 < p) (g : 0 < q) (e : rect p q ⊆ rect r s) : p ≤ r ∧ q ≤ s := by
    have v := e (show coord.symm (p,q) ∈ rect p q from
      ⟨_,⟨⟨by linarith,le_rfl⟩,by linarith,le_rfl⟩,rfl⟩)
    obtain ⟨y,hy,ey⟩ := v
    rw [coord.symm.injective ey] at hy
    exact ⟨hy.1.2,hy.2.2⟩
  exact ⟨le_antisymm (sub ha hb eq.le).1 (sub hc hd eq.ge).1,
    le_antisymm (sub ha hb eq.le).2 (sub hc hd eq.ge).2⟩

theorem add_rect {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    rect a b + rect c d = rect (a+c) (b+d) := by
  unfold rect
  rw [← Set.image_add,prod_add_prod_comm,Icc_add_Icc (by linarith) (by linarith),
    Icc_add_Icc (by linarith) (by linarith),neg_add,neg_add]

def along (a t : ℝ) := ∫ x in Icc (-a) a, Real.exp (x * t)

theorem transform (a b : ℝ) (w : X) :
    laplace (rect a b) w = along a (w 0) * along b (w 1) := by
  have mp : MeasurePreserving coord.toHomeomorph.toMeasurableEquiv :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)
  let B := Icc (-a) a ×ˢ Icc (-b) b
  let f (z : ℝ × ℝ) := Real.exp (z.1 * w 0) * Real.exp (z.2 * w 1)
  have e : laplace (rect a b) w = ∫ z in B, f z := by
    rw [laplace,← integral_indicator (show MeasurableSet B from
      measurableSet_Icc.prod measurableSet_Icc),← mp.integral_comp']
    have cl : MeasurableSet (rect a b) := ((isCompact_Icc.prod isCompact_Icc).image
      coord.symm.continuous).measurableSet
    rw [← integral_indicator cl]
    apply integral_congr_ae
    filter_upwards with x
    change (rect a b).indicator _ x = B.indicator f (coord x)
    have mem : x ∈ rect a b ↔ coord x ∈ B := by
      exact coord_image
    by_cases h : x ∈ rect a b
    · rw [indicator_of_mem h,indicator_of_mem (mem.mp h)]
      change Real.exp ⟪w,x⟫ = Real.exp (x 0 * w 0) * Real.exp (x 1 * w 1)
      rw [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Real.inner_apply,Real.exp_add,mul_comm (w 0),mul_comm (w 1)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt mem.mpr h)]
  rw [e,Measure.volume_eq_prod,← Measure.prod_restrict]
  exact integral_prod_mul (fun x => Real.exp (x * w 0)) (fun y => Real.exp (y * w 1))

end Matheron.DoubleTilt.Boxes
