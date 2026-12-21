import GridFrontier
import BoxDisk

/-! The centred contact matrix alone does not count the shapes, even
for two compact convex panels with full rectangular fibres. No Liu
factorization for the selected summands is asserted here. -/

open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
local notation "Frame" => (E₆ ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))

namespace Boxes

local notation "Index" => Rays (univ : Set ℝ)

private def tip (i : Index) := ‖normal i‖⁻¹ • normal i

private theorem norm_pos (i : Index) : 0 < ‖normal i‖ := by
  apply norm_pos_iff.mpr
  intro e
  have h := congrArg (fun u : X => u 0) e
  exact i.2.ne (by simpa [normal,ray,unit2] using h)

private theorem unit (i : Index) : ‖tip i‖ = 1 := by
  rw [tip,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_pos i).ne']

private theorem expose (row : Bool) : Exposes (panel row) univ tip := by
  intro i
  rw [base,panel_base]
  have h := expose_unit (unit i) (norm_pos i)
    (show normal i = ‖normal i‖ • tip i from (smul_inv_smul₀ (norm_pos i).ne' _).symm)
  exact ⟨(unit i).le,fun y hy => (h y hy).1,
    fun y hy sup => (h y hy).2 (sup _ (unit i).le)⟩

private def fig (row : Bool) (x : X) (h : ‖x‖ ≤ 1) : Figure :=
  let b := section_body row h
  ⟨sectionBox row x,b.convex,b.compact,b.full.mono interior_subset⟩

def family (row : Bool) : Family (panel row) where
  slopes := univ
  generic := univ_mem
  point := tip
  exposed := expose row
  shape := fun i => fig row (tip i) (unit i).le
  shift := fun _ => 0
  section_eq := by
    intro i
    change {v : X | ‖tip i‖ ≤ 1 ∧ v ∈ sectionBox row (tip i)} = sectionBox row (tip i) + {0}
    simp [unit]
  symmetric := by
    intro i
    cases row <;> exact symmetric _ _
  same := by
    intro i j h
    exact ConvexBody.ext (congrArg (sectionBox row) h)

private theorem tip_sq (i : Index) :
    (tip i 0) ^ 2 * (1 + (i.1 : ℝ) ^ 2) = 1 := by
  have eq : tip i 1 = (i.1 : ℝ) * tip i 0 := by
    simp [tip,normal,ray,unit2]
    ring
  have n := EuclideanSpace.norm_sq_eq (tip i)
  rw [unit,one_pow,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,eq] at n
  linear_combination -n

theorem finite_slopes (row : Bool) (i : (family row).idx) :
    ((family row).slope '' {k | (family row).sets k = (family row).sets i}).Finite := by
  apply (Set.finite_singleton (-(i.1:ℝ))).insert (i.1:ℝ) |>.subset
  rintro _ ⟨k,hk,rfl⟩
  have eq := width_eq (row := row) (unit k).le (unit i).le hk
  have l := tip_sq k
  rw [eq] at l
  have nz := left_ne_zero_of_mul ((tip_sq i).trans_ne one_ne_zero)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel (mul_left_cancel₀ nz (l.trans (tip_sq i).symm)))

theorem no_repetition (row : Bool) : (family row).WithoutRepetition := by
  apply Family.without_repetition
  rintro ⟨i,h⟩
  exact h (finite_slopes row i)

theorem rectangle_grid : CentredGrid (family true) (family false) := by
  have h (i : (family true).idx) (j : (family false).idx) : (family true).sets i + (family false).sets j =
      rect (width (tip i) + 1) (1 + width (tip j)) :=
    add_rect (widths (unit i).le).1 zero_lt_one zero_lt_one (widths (unit j).le).1
  refine ⟨fun i j => ?_,0,0,fun w => ?_⟩
  · rw [h]
    exact rect_body (add_pos (widths (unit i).le).1 zero_lt_one)
      (add_pos zero_lt_one (widths (unit j).le).1)
  · refine ⟨fun i => Polynomial.C (along (width (tip i)+1) (w 0)),
      fun j => Polynomial.C (along (1+width (tip j)) (w 1)),by simp,by simp,fun i j => ?_⟩
    simp only [h,transform,Polynomial.eval_C]

/-- At every slope both signs occur. All fibres and all sums have
interior, and neither range of shapes is countable. -/
theorem uncountable_grid :
    ∃ (I J : Set (X × X)) (F : Family I) (G : Family J),
      IsCompact I ∧ Convex ℝ I ∧ IsCompact J ∧ Convex ℝ J ∧ CentredGrid F G ∧
      (∀ i, Body (F.sets i)) ∧ (∀ j, Body (G.sets j)) ∧
      ¬ (range F.sets).Countable ∧ ¬ (range G.sets).Countable :=
  ⟨_,_,family true,family false,panel_compact _,panel_convex _,panel_compact _,panel_convex _,
    rectangle_grid,fun i => section_body true (unit i).le,fun j => section_body false (unit j).le,
    (no_repetition true).many_shapes,(no_repetition false).many_shapes⟩

end Boxes
end Matheron.DoubleTilt
