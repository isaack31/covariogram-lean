import ClassificationFive
import ClassificationFour
import SummandRank
import Mixing

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron.Slice
open Fibre

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A direct factor of a lower-dimensional summand must vary on the
summand itself. An ambient projection constant there does not count. -/
def Factors (P : Set V) : Prop :=
  ∃ r : V →ₗ[ℝ] V, (∀ x, r (r x) = r x) ∧ Mix r P ∧
    (∃ x ∈ P, ∃ y ∈ P, r (x-y) ≠ 0) ∧ (∃ x ∈ P, ∃ y ∈ P, r (x-y) ≠ x-y)

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {P Q : Set V}

omit [FiniteDimensional ℝ X] in
private theorem varies (e : V ≃ₗ[ℝ] (X × Y))
    (h : finrank ℝ Y < finrank ℝ (directions P)) :
    ∃ x ∈ P, ∃ y ∈ P, (e (x-y)).1 ≠ 0 := by
  by_contra! fixed
  let f := (LinearMap.fst ℝ X Y).comp e.toLinearMap
  have sub : directions P ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact fixed x hx y hy
  let g := ((LinearMap.snd ℝ X Y).comp e.toLinearMap).comp (directions P).subtype
  have inj : Function.Injective g := by
    intro x y he
    have fst (v : directions P) : (e v).1 = 0 := sub v.property
    exact Subtype.ext (e.injective (Prod.ext ((fst x).trans (fst y).symm) he))
  exact h.not_ge (LinearMap.finrank_le_finrank_of_injective inj)

/-- A sufficiently large summand of a product inherits two nontrivial
factors. No full-dimensionality of the summand in V is required. -/
theorem factors_of_product (k : IsCompact P) (c : Convex ℝ P) (l : IsCompact Q)
    (n : Q.Nonempty) (e : V ≃ₗ[ℝ] (X × Y)) (s : X × Y) {A : Set X} {B : Set Y}
    (h : (fun x => e x - s) '' (P+Q) = A ×ˢ B)
    (a : finrank ℝ X < finrank ℝ (directions P))
    (b : finrank ℝ Y < finrank ℝ (directions P)) : Factors P := by
  let r := e.symm.toLinearMap.comp
    ((((LinearMap.fst ℝ X Y).prod (0 : X × Y →ₗ[ℝ] Y))).comp e.toLinearMap)
  have er (x : V) : e (r x) = ((e x).1,0) := e.apply_symm_apply _
  have mix : Mix r (P+Q) := by
    intro x hx y hy
    have mem (z : V) : e z - s ∈ A ×ˢ B ↔ z ∈ P+Q := by
      rw [← h]
      have inj : Function.Injective (fun w => e w - s) :=
        fun _ _ he => e.injective (sub_left_inj.mp he)
      exact inj.mem_set_image
    apply (mem _).mp
    rw [map_add,er,map_sub]
    constructor
    · change (e y).1 + ((e x).1 - (e y).1) - s.1 ∈ A
      rw [show (e y).1 + ((e x).1 - (e y).1) = (e x).1 by abel]
      exact ((mem x).mpr hx).1
    · change (e y).2 + 0 - s.2 ∈ B
      rw [add_zero]
      exact ((mem y).mpr hy).2
  obtain ⟨x,hx,y,hy,xy⟩ := varies e b
  obtain ⟨z,hz,w,hw,zw⟩ := varies (e.trans (LinearEquiv.prodComm ℝ X Y)) a
  refine ⟨r,fun t => e.injective (by rw [er,er]),mix.summand k c l n,
    ⟨x,hx,y,hy,?_⟩,⟨z,hz,w,hw,?_⟩⟩
  · intro f
    have j := er (x-y)
    rw [f,map_zero] at j
    exact xy (congrArg Prod.fst j.symm)
  · intro f
    have j := er (z-w)
    rw [f] at j
    exact zw (congrArg Prod.snd j)

local notation "E₅" => EuclideanSpace ℝ (Fin 5)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-- The rigidity used on a three-dimensional slice of a summand.
The partner L need not be given in sum coordinates. -/
theorem unique_five {A B L : Set E₅} (h : Body (A+B)) (j : Body L)
    (k : IsCompact B) (c : Convex ℝ B) (l : IsCompact A) (n : A.Nonempty)
    (rank : finrank ℝ (directions B) = 4) (no : ¬ Factors B)
    (eq : covariogram (A+B) = covariogram L) : Equivalent (A+B) L := by
  by_contra bad
  obtain ⟨e,_,_,s,_,_,_,m,_⟩ := (classification_five h j).mp ⟨eq,bad⟩
  rw [add_comm A B] at m
  exact no (factors_of_product k c l n e s m (by simp [rank,finrank_prod])
    (by simp [rank,finrank_prod]))

theorem unique_four {A B L : Set E₄} (h : Body (A+B)) (j : Body L)
    (k : IsCompact B) (c : Convex ℝ B) (l : IsCompact A) (n : A.Nonempty)
    (rank : finrank ℝ (directions B) = 4) (no : ¬ Factors B)
    (eq : covariogram (A+B) = covariogram L) : Equivalent (A+B) L := by
  by_contra bad
  obtain ⟨e,_,_,s,_,_,_,m,_⟩ := (classification_four h j).mp ⟨eq,bad⟩
  rw [add_comm A B] at m
  exact no (factors_of_product k c l n e s m (by simp [rank,finrank_prod])
    (by simp [rank,finrank_prod]))

end Matheron.Slice
