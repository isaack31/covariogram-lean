import RectangleScales
import InteriorSide

/-! A common linear frame forces a constant family of full rectangles.
The other family can consist only of the two transverse segment shapes. -/
open ConvexBody Matheron.Spectrum Matheron.FourRays
open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (X ≃L[ℝ] (ℝ × ℝ))
local notation "Coords" => ((X × X) × X)
variable {K L P Q : Set E} {p q : E} {f g : V → ℂ} {m : ℕ → ℕ}
    {φ : E ≃L[ℝ] Coords} {I J : Set (X × X)} {F : Family I} {G : Family J}
    {U : X →L[ℝ] E} {b : BaseContact K} {T : Figure} {v : X} {e : Frame}

namespace Rectangles

theorem InFrame.four {A : Set X} {a b : ℝ} (s : InFrame e A a b) : FourHull A := by
  let p := (a,b)
  let q := (a,-b)
  have corners : ({-a,a} : Set ℝ) ×ˢ ({-b,b} : Set ℝ) = {p,q,-p,-q} := by
    ext ⟨x,y⟩
    simp only [p,q,mem_prod,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq,Prod.neg_mk,neg_neg]
    tauto
  refine ⟨e.symm p,e.symm q,Set.image_injective.mpr e.injective ?_⟩
  rw [s.image,box,← segment_eq_Icc (neg_le_self s.width),← segment_eq_Icc (neg_le_self s.height),
    ← convexHull_pair,← convexHull_pair,← convexHull_prod,corners]
  change _ = e.toLinearEquiv.toLinearMap '' convexHull ℝ _
  rw [LinearMap.image_convexHull]
  simp only [image_insert_eq,image_singleton,map_neg,
    show e.toLinearEquiv.toLinearMap (e.symm p) = p from e.apply_symm_apply _,
    show e.toLinearEquiv.toLinearMap (e.symm q) = q from e.apply_symm_apply _]

theorem InFrame.thin {A : Set X} {a b : ℝ} (s : InFrame e A a b)
    (thin : ¬ (interior A).Nonempty) : a = 0 ∨ b = 0 := by
  by_contra! h
  have ha := s.width.lt_of_ne h.1.symm
  have hb := s.height.lt_of_ne h.2.symm
  apply thin
  have full : (interior (e.toHomeomorph '' A)).Nonempty := by
    change (interior (e '' A)).Nonempty
    rw [s.image,box,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨(0,0),⟨neg_lt_zero.mpr ha,ha⟩,neg_lt_zero.mpr hb,hb⟩
  rw [← e.toHomeomorph.image_interior] at full
  exact full.of_image

theorem Framed.swap (s : Framed e F) : Framed (turn e) F := by
  intro i
  obtain ⟨_,_,a⟩ := s i
  exact ⟨_,_,a.swap⟩

/-- Two distinct thin shapes on a controlled side exhaust that side.
Their nonzero coordinates are complementary. -/
def TwoSegments (e : Frame) (F : Family I) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    (∃ i, InFrame e (F.sets i) a 0) ∧ (∃ k, InFrame e (F.sets k) 0 b) ∧
    ∀ j, InFrame e (F.sets j) a 0 ∨ InFrame e (F.sets j) 0 b

theorem two_segments (law : SectionControl F J) (few : (range F.sets).Countable)
    (varies : ¬ F.Fixed) (frame : Framed e F) (thin : ∀ i, ¬ (interior (F.sets i)).Nonempty) :
    TwoSegments e F := by
  choose a b s using frame
  have z (i) := (s i).thin (thin i)
  have one (i k) (eq : a i = a k ∨ b i = b k) : F.sets i = F.sets k := by
    by_cases h : F.shape i = F.shape k
    · exact congrArg (fun T : Figure => (T : Set X)) h
    exact (eq.elim (different law few (s i) (s k) h)
      (different law few (s i).swap (s k).swap h)).elim
  obtain ⟨i,k,ne⟩ := not_forall.mp varies |>.imp fun _ h => not_forall.mp h
  have da := different law few (s i) (s k) ne
  have db := different law few (s i).swap (s k).swap ne
  have hit : ∃ u v, 0 < a u ∧ b u = 0 ∧ a v = 0 ∧ 0 < b v := by
    have ai := (s i).width
    have bi := (s i).height
    have ak := (s k).width
    have bk := (s k).height
    have zi := z i
    have zk := z k
    rcases zi with h|h
    · exact ⟨k,i,by grind⟩
    exact ⟨i,k,by grind⟩
  obtain ⟨u,v,pa,bu,av,pb⟩ := hit
  have su := s u
  have sv := s v
  rw [bu] at su
  rw [av] at sv
  refine ⟨_,_,pa,pb,⟨u,su⟩,⟨v,sv⟩,fun j => ?_⟩
  rcases z j with h|h
  · exact .inr (by rw [one j v (.inl (h.trans av.symm))]; exact sv)
  exact .inl (by rw [one j u (.inr (h.trans bu.symm))]; exact su)

def LastBox (e : Frame) (F : Family I) (G : Family J) :=
  F.Fixed ∧ Framed e F ∧ (∀ i, (interior (F.sets i)).Nonempty) ∧ TwoSegments e G

theorem last_box (grid : CentredGrid F G) (law : SectionControl G I) (s : FixedCase F G)
    (rows : Framed e F) (cols : Framed e G)
    (count : Both e F → (range G.sets).Countable) : LastBox e F G := by
  obtain ⟨r,hr⟩ := (dense_of_mem_residual F.generic).nonempty
  let i : F.idx := (⟨r,hr⟩,⟨1,abs_one⟩)
  have thin (j : G.idx) : ¬ (interior (G.sets j)).Nonempty := by
    intro full
    obtain ⟨_,_,x⟩ := rows i
    obtain ⟨_,_,y⟩ := cols j
    exact s.no_four i j ⟨(G.shape j).convex,(G.shape j).isCompact,full⟩ (grid.body i j) (x.add y).four
  obtain ⟨t,ht⟩ := (dense_of_mem_residual G.generic).nonempty
  let j : G.idx := (⟨t,ht⟩,⟨1,abs_one⟩)
  have full (u : F.idx) := (s.full u j).resolve_right (thin j)
  exact ⟨s.fixed,rows,full,two_segments law
    (count ⟨wide_of_interior e i (full i),wide_of_interior _ i (full i)⟩) s.varies cols thin⟩

theorem reduce (grid : CentredGrid F G) (cases : RemainingCases F G)
    (left : SectionControl F J) (right : SectionControl G I) (inside : InteriorAlternative F G)
    (rows : Framed e F) (cols : Framed e G)
    (cf : Both e G → (range F.sets).Countable) (cg : Both e F → (range G.sets).Countable) :
    LastBox e F G ∨ LastBox e G F := by
  rcases cases with a|b|⟨nf,ng,_⟩
  · exact .inl (last_box grid right a rows cols cg)
  · exact .inr (last_box grid.swap left b cols rows cf)
  exfalso
  have reject (f : (range F.sets).Countable) (g : (range G.sets).Countable) :=
    (fixed_side grid left f (G.repeats_of_countable g) rows cols).elim nf ng
  rcases inside.either with h|h
  · obtain ⟨i,hi⟩ := h.some
    have g := cg ⟨wide_of_interior _ i hi,wide_of_interior _ i hi⟩
    exact reject (cf ⟨wide_of_variation right g ng cols,wide_of_variation right g ng cols.swap⟩) g
  obtain ⟨j,hj⟩ := h.some
  have f := cf ⟨wide_of_interior _ j hj,wide_of_interior _ j hj⟩
  exact reject f (cg ⟨wide_of_variation left f nf rows,wide_of_variation left f nf rows.swap⟩)

end Rectangles

open Rectangles

theorem RayGrid.rectangles (ray : RayGrid K f g p q m φ F G)
    (hK : Body K) (fac : Factorization K L f g) (hk : StrictMono m)
    (uf : UniformExpansion (recentered f p) (pencil (second φ)))
    (ug : UniformExpansion (recentered g q) (pencil (first φ)))
    (grid : CentredGrid F G) (cases : RemainingCases F G) (inside : InteriorAlternative F G)
    (left : SectionControl F J) (right : SectionControl G I)
    (e : Frame) (rows : Framed e F) (cols : Framed e G) :
    LastBox e F G ∨ LastBox e G F := by
  obtain ⟨a,b,ea,eb,r⟩ := ray
  exact reduce grid cases left right inside rows cols
    (countable_shapes hK fac.analyticA fac.typeA hk ug grid.body a b ea r rows cols)
    (countable_shapes hK fac.analyticB fac.typeB hk uf grid.swap.body b a eb
      (fun j i => (r i j).flip) cols rows)

end Matheron.DoubleTilt
