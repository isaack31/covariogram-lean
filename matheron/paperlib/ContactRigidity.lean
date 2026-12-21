import ContactLaplace
import CentredPairs

/-! The nonpolygonal case of the planar comparison in Theorem 39.
A single nonpolygonal sum in a rectangle suffices. -/
open Set Matheron.Contact Matheron.Mean Matheron.Spectrum Matheron.FourRays
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary

variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {C : ι → Figure} {T : κ → Figure}
    {d e : ℕ}

local notation "A" => (fun i => (C i : Set Plane))
local notation "B" => (fun j => (T j : Set Plane))

/-- A nonpolygonal corner forces equality of the row or column shapes. -/
theorem ContactMatrix.nonpolygonal (grid : ContactMatrix x y A B d e)
    (body : ∀ i j, Body (A i + B j)) (sym : ∀ i j, -(A i + B j) = A i + B j)
    {r : ι} {b : κ} (row : Copies x A r ((d+1)*e+1)) (col : Copies y B b (d+1))
    (i k : ι) (j l : κ) (a : ¬ FiniteHull (A i + B j)) : C i = C k ∨ T j = T l := by
  have p : Nonpolygon (C i + T j) := ⟨body i j,sym i j,a⟩
  have fs := grid.fourSum body row col i k j l
  rcases @centred_product (C i + T j) (C k + T l) (C i + T l) (C k + T j) p
      (body k l) (body i l) (body k j) (sym k l) (sym i l) (sym k j) fs with ⟨eq,_⟩|⟨eq,_⟩
  · right
    apply eq_support
    intro u _
    have h := congrArg (fun K : Figure => K.innerSupportFun u) eq
    simpa only [ConvexBody.innerSupportFun_add,add_right_inj] using h
  · left
    apply eq_support
    intro u _
    have h := congrArg (fun K : Figure => K.innerSupportFun u) eq
    simpa only [ConvexBody.innerSupportFun_add,add_left_inj] using h

/-- Only variation of both families is needed to force finite hulls.
No homothety hypothesis or restriction on the multiplicity of a shape. -/
theorem ContactMatrix.polygon_or_fixed (grid : ContactMatrix x y A B d e)
    (body : ∀ i j, Body (A i + B j)) (sym : ∀ i j, -(A i + B j) = A i + B j)
    {r : ι} {b : κ} (row : Copies x A r ((d+1)*e+1)) (col : Copies y B b (d+1)) :
    (∀ i k, C i = C k) ∨ (∀ j l, T j = T l) ∨
      (∀ i, FiniteHull (A i)) ∧ ∀ j, FiniteHull (B j) := by
  by_cases left : ∀ i k, C i = C k
  · exact Or.inl left
  right
  by_cases right : ∀ j l, T j = T l
  · exact Or.inl right
  right
  have finite (i : ι) (j : κ) : FiniteHull (A i + B j) := by
    by_contra inf
    have test := grid.nonpolygonal body sym row col
    obtain ⟨k,hk⟩ := not_forall.mp (show ¬ ∀ k, C i = C k from
      fun h => left fun p q => (h p).symm.trans (h q))
    have same (l) := (test i k j l inf).resolve_left hk
    exact right fun p q => (same p).symm.trans (same q)
  refine ⟨fun i => (finite i b).left (C i).convex (T b).convex (T b).isCompact (T b).nonempty,
    fun j => ?_⟩
  have f := finite r j
  rw [add_comm] at f
  exact f.left (T j).convex (C r).convex (C r).isCompact (C r).nonempty

/-- Earlier one-exception statement, now an immediate consequence. -/
theorem ContactMatrix.one_exception (grid : ContactMatrix x y A B d e)
    (body : ∀ i j, Body (A i + B j)) (sym : ∀ i j, -(A i + B j) = A i + B j)
    {r : ι} {b : κ} (row : Copies x A r ((d+1)*e+1)) (col : Copies y B b (d+1))
    (left : ¬ ∀ i k, C i = C k) (right : ¬ ∀ j l, T j = T l) :
    ((∀ i, FiniteHull (A i)) ∧ ∀ j l, ¬ FiniteHull (B j) → ¬ FiniteHull (B l) → T j = T l) ∨
    ((∀ j, FiniteHull (B j)) ∧ ∀ i k, ¬ FiniteHull (A i) → ¬ FiniteHull (A k) → C i = C k) := by
  obtain ⟨ca,cb⟩ := ((grid.polygon_or_fixed body sym row col).resolve_left left).resolve_left right
  exact Or.inl ⟨ca,fun j _ hj _ => (hj (cb j)).elim⟩

/-- At the countability step of Theorem 39, variation on both sides
leaves only finite convex hulls, including segments and points. -/
theorem ContactMatrix.polygonal_of_variation (grid : ContactMatrix x y A B d e)
    (body : ∀ i j, Body (A i + B j)) (sym : ∀ i j, -(A i + B j) = A i + B j)
    (mx : ¬ (range x).Countable) (my : ¬ (range y).Countable)
    (ca : (range A).Countable) (cb : (range B).Countable)
    (left : ¬ ∀ i k, C i = C k) (right : ¬ ∀ j l, T j = T l) :
    (∀ i, FiniteHull (A i)) ∧ ∀ j, FiniteHull (B j) := by
  obtain ⟨_,hr⟩ := exists_recurs mx ca
  obtain ⟨_,hb⟩ := exists_recurs my cb
  exact ((grid.polygon_or_fixed body sym (hr.copies _) (hb.copies _)).resolve_left left).resolve_left right

end Matheron.Boundary
