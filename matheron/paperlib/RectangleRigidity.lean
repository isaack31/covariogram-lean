import RectangleZero
import PhysicalComparison

/-! No change in just one coordinate is possible on a controlled side.
For a pair of rows and columns the common frame may be arbitrary. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Boundary
open scoped Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Coords" => (X ≃L[ℝ] (ℝ × ℝ))
variable {I J : Set (X × X)} {F : Family I} {G : Family J}

namespace Rectangles
variable {e : Coords} {A B : Set X} {a b d : ℝ}

theorem extend (s : InFrame e A a b) (t : InFrame e B a d) (lt : b < d) :
    ∃ z : X, z ≠ 0 ∧ B = A + rod z := by
  let z := e.symm (0,d-b)
  have ez : e z = (0,d-b) := e.apply_symm_apply _
  have nz : z ≠ 0 := by
    intro bad
    rw [bad,map_zero] at ez
    exact (sub_ne_zero.mpr lt.ne') (congrArg Prod.snd ez.symm)
  have ezr : e '' rod z = box 0 (d-b) := by
    let j := LinearMap.inr ℝ ℝ ℝ
    have form : box 0 (d-b) = j '' Icc (-(d-b)) (d-b) := by
      unfold box
      rw [neg_zero,Icc_self]
      ext ⟨x,y⟩
      constructor
      · rintro ⟨hx,hy⟩
        exact ⟨y,hy,Prod.ext (mem_singleton_iff.mp hx).symm rfl⟩
      rintro ⟨u,hu,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (0,u) = (x,y) from eq)
      exact ⟨rfl,hu⟩
    rw [form,rod,← segment_eq_Icc (neg_le_self (sub_nonneg.mpr lt.le)),
      ← convexHull_pair,← convexHull_pair]
    change e.toLinearEquiv.toLinearMap '' convexHull ℝ {-z,z} = _
    rw [LinearMap.image_convexHull,j.image_convexHull]
    simp only [image_insert_eq,image_singleton,map_neg,show e.toLinearEquiv.toLinearMap z = j (d-b) from ez]
  have u : InFrame e (rod z) 0 (d-b) := ⟨le_rfl,sub_nonneg.mpr lt.le,ezr⟩
  refine ⟨z,nz,Set.image_injective.mpr e.injective ?_⟩
  rw [t.image,(s.add u).image,add_zero,add_sub_cancel]

/-- On one controlled family, two different shapes must differ in
both coordinates, including when one of the half-lengths vanishes. -/
theorem different (law : SectionControl F J) (few : (range F.sets).Countable)
    {i k : F.idx} {a' b' : ℝ} (s : InFrame e (F.sets i) a b)
    (t : InFrame e (F.sets k) a' b') (ne : F.shape i ≠ F.shape k) : a ≠ a' := by
  rintro rfl
  rcases lt_trichotomy b b' with lt|eq|gt
  · obtain ⟨z,nz,h⟩ := extend s t lt
    exact law.no_extension few i k nz h
  · subst b'
    exact ne (SetLike.ext' (Set.image_injective.mpr e.injective (s.image.trans t.image.symm)))
  obtain ⟨z,nz,h⟩ := extend t s gt
  exact law.no_extension few k i nz h

private theorem pin (grid : CentredGrid F G) (r : F.Repeats)
    {i k : F.idx} {j l : G.idx} (compare : G.Comparable j l)
    {a' b' d' h h' : ℝ}
    (s : InFrame e (F.sets i) a b) (t : InFrame e (F.sets k) a' b')
    (u : InFrame e (G.sets j) d h) (v : InFrame e (G.sets l) d' h')
    (ne : a ≠ a') : d = d' := by
  have cmp : G.Comparable l j := compare.imp_right Eq.symm
  by_contra bad
  rcases ne.lt_or_gt with lt|gt <;> rcases lt_or_gt_of_ne bad with x|y
  · exact ordered t s v u (grid.body k l) (grid.body k j) (grid.body i l)
      (grid.rectangle (.inl r) cmp).1 lt x
  · exact ordered t s u v (grid.body k j) (grid.body k l) (grid.body i j)
      (grid.rectangle (.inl r) compare).1 lt y
  · exact ordered s t v u (grid.body i l) (grid.body i j) (grid.body k l)
      (grid.rectangle (.inl r) cmp).1 gt x
  exact ordered s t u v (grid.body i j) (grid.body i l) (grid.body k j)
    (grid.rectangle (.inl r) compare).1 gt y

/-- Two unequal rows already force two comparable columns to agree.
The rows need only be members of a countable family. -/
theorem same_columns (grid : CentredGrid F G) (law : SectionControl F J)
    (few : (range F.sets).Countable) {i k : F.idx} {j l : G.idx}
    (ne : F.shape i ≠ F.shape k) (compare : G.Comparable j l)
    {a' b' d' h h' : ℝ}
    (s : InFrame e (F.sets i) a b) (t : InFrame e (F.sets k) a' b')
    (u : InFrame e (G.sets j) d h) (v : InFrame e (G.sets l) d' h') :
    G.shape j = G.shape l := by
  have r := F.repeats_of_countable few
  have eq := pin grid r compare s t u v (different law few s t ne)
  have eq' := pin grid r compare s.swap t.swap u.swap v.swap
    (different law few s.swap t.swap ne)
  subst d'
  subst h'
  exact SetLike.ext' (Set.image_injective.mpr e.injective (u.image.trans v.image.symm))

def Framed (e : Coords) (F : Family I) := ∀ i, ∃ a b, InFrame e (F.sets i) a b

theorem fixed_side (grid : CentredGrid F G) (law : SectionControl F J)
    (few : (range F.sets).Countable) (r : G.Repeats)
    (f : Framed e F) (g : Framed e G) : F.Fixed ∨ G.Fixed := by
  by_cases fixed : F.Fixed
  · exact .inl fixed
  unfold Family.Fixed at fixed
  push Not at fixed
  obtain ⟨i,k,ne⟩ := fixed
  obtain ⟨_,_,s⟩ := f i
  obtain ⟨_,_,t⟩ := f k
  refine .inr (fun j l => ?_)
  obtain ⟨_,_,u⟩ := g j
  obtain ⟨_,_,v⟩ := g l
  exact same_columns grid law few ne (.inl r) s t u v

end Rectangles
end Matheron.DoubleTilt
