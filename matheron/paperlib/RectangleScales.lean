import RectangleAxis
import RectangleRigidity

/-! A single opposite section fixes a countable set of widths for a
whole family. The sign of the moving normal is treated separately. -/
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

theorem countable_widths (M : Set F.idx) (hK : Body K) (an : AnalyticOnNhd ℂ f univ) (typ : FiniteType f)
    (hk : StrictMono m) (expan : UniformExpansion (recentered g q) (pencil U))
    (sym : -(T : Set X) = T) (pos : 0 < T.innerSupportFun (direction e))
    (body : ∀ i, Body (F.sets i + (T : Set X)))
    (A : F.idx → BaseContact K) (axes : ∀ i, (A i).axis = axis (U (normal i)))
    (rows : ∀ i, PhysicalRays K f g p q m φ (A i) b
      (F.sets i + {F.shift i}) ((T : Set X) + {v}))
    {a c : F.idx → ℝ} (sums : ∀ i ∈ M, InFrame e (F.sets i + (T : Set X)) (a i) (c i)) :
    (a '' M).Countable := by
  obtain ⟨D,along⟩ := expan
  let w := axis (U (unit2 1))
  have verticals (t : ℂ) : Along (recentered g q) (t • w) D :=
    along _ ⟨0,t,by
      ext1 z
      change t * w z = (0:ℂ) * _ + t * w z
      rw [zero_mul,zero_add]⟩
  let S (β : Sign) := {s : ↥F.slopes // (s,β) ∈ M}
  let idx (β : Sign) (s : S β) : F.idx := (s.val,β)
  have each (β : Sign) : (range (a ∘ idx β)).Countable := by
    choose d l R tilted nz many zero using fun s : S β =>
      (rows (idx β s)).leading_zeros hK an typ hk sym pos
    let x (s : S β) := ((β:ℝ):ℂ) * (s.val.val:ℂ)
    have inj : Function.Injective x := fun s t h =>
      Subtype.ext (Subtype.ext (Complex.ofReal_injective
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr β.ne) h)))
    let r (s : S β) := (a (idx β s))⁻¹
    have pr (s) : 0 < r s := inv_pos.mpr ((sums _ s.property).pos (body _)).1
    have few : (range r).Countable := by
      refine countable_row_scales (K := K) (a := ((β:ℝ):ℂ) • axis (U (unit2 0)))
        (j := b.axis) (w := axis (vertical φ (direction e))) (Z := fibreRatio K b.frame b.x)
        (g := f) (q := p) verticals inj countable_periods r pr d l R ?_ nz many ?_
      · intro s
        have eq : (A (idx β s)).axis = ((β:ℝ):ℂ) • axis (U (unit2 0)) + x s • w := by
          rw [axes,normal,map_smul U,← axis_scale,ray,map_add U,map_smul U,map_add,← axis_scale,
            smul_add,smul_smul]
        rw [← eq]
        exact tilted s
      intro s z hz
      exact (sums _ s.property).scale (body _) (zero s z hz)
    apply (few.image Inv.inv).mono
    rintro _ ⟨s,rfl⟩
    exact ⟨r s,⟨s,rfl⟩,inv_inv _⟩
  let p : Sign := ⟨1,abs_one⟩
  let n : Sign := ⟨-1,by simp⟩
  apply ((each p).union (each n)).mono
  rintro _ ⟨⟨s,β⟩,mem,rfl⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp β.property with h|h
  · rw [show β = p from Subtype.ext h] at mem ⊢
    exact .inl ⟨⟨s,mem⟩,rfl⟩
  rw [show β = n from Subtype.ext h] at mem ⊢
  exact .inr ⟨⟨s,mem⟩,rfl⟩

/-- The two widths may be supplied by different opposite sections.
In particular two transverse coordinate segments suffice. -/
def Wide (e : Frame) (G : Family J) := ∃ j, 0 < (G.shape j).innerSupportFun (direction e)

abbrev turn (e : Frame) := e.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

def Both (e : Frame) (G : Family J) := Wide e G ∧ Wide (turn e) G

theorem wide_of_interior (e : Frame) (j : G.idx) (h : (interior (G.sets j)).Nonempty) :
    Wide e G := by
  refine ⟨j,?_⟩
  rw [support_eq]
  exact (panel_axis (T := G.sets j) ⟨(G.shape j).convex,(G.shape j).isCompact,h⟩
    (G.symmetric j) (direction_ne e)).1

theorem wide_of_variation (law : SectionControl F J) (few : (range F.sets).Countable)
    (varies : ¬ F.Fixed) (frame : Framed e F) : Wide e F := by
  obtain ⟨i,k,ne⟩ := not_forall.mp varies |>.imp fun _ h => not_forall.mp h
  obtain ⟨a,b,s⟩ := frame i
  obtain ⟨d,h,t⟩ := frame k
  have pos {j : F.idx} {w h : ℝ} (m : InFrame e (F.sets j) w h) (p : 0 < w) : Wide e F := by
    have mem : (w,0) ∈ e '' F.sets j := by
      rw [m.image]
      exact ⟨⟨neg_le_self p.le,le_rfl⟩,neg_nonpos.mpr m.height,m.height⟩
    obtain ⟨x,hx,eq⟩ := mem
    refine ⟨j,lt_of_lt_of_le ?_ (inner_le_innerSupportFun (direction e) hx)⟩
    rw [real_inner_comm,inner_direction,eq]
    exact p
  rcases (different law few s t ne).lt_or_gt with lt|gt
  · exact pos t (s.width.trans_lt lt)
  exact pos s (t.width.trans_lt gt)

theorem countable_shapes_on (M : Set F.idx) (hK : Body K) (an : AnalyticOnNhd ℂ f univ) (typ : FiniteType f)
    (hk : StrictMono m) (expan : UniformExpansion (recentered g q) (pencil U))
    (body : ∀ i j, Body (F.sets i + G.sets j))
    (A : F.idx → BaseContact K) (B : G.idx → BaseContact K)
    (axes : ∀ i, (A i).axis = axis (U (normal i)))
    (rows : ∀ i j, PhysicalRays K f g p q m φ (A i) (B j)
      (F.sets i + {F.shift i}) (G.sets j + {G.shift j}))
    (frame : ∀ i ∈ M, ∃ a b, InFrame e (F.sets i) a b)
    (N : Set G.idx) (other : ∀ j ∈ N, ∃ a b, InFrame e (G.sets j) a b)
    (wide : (∃ j ∈ N, 0 < (G.shape j).innerSupportFun (direction e)) ∧
      ∃ l ∈ N, 0 < (G.shape l).innerSupportFun (direction (turn e))) : (F.sets '' M).Countable := by
  have pick (i : F.idx) : ∃ a b, i ∈ M → InFrame e (F.sets i) a b := by
    by_cases h : i ∈ M
    · obtain ⟨a,b,t⟩ := frame i h
      exact ⟨a,b,fun _ => t⟩
    exact ⟨0,0,fun u => (h u).elim⟩
  choose a c boxes using pick
  obtain ⟨⟨j,mj,hj⟩,⟨l,ml,hl⟩⟩ := wide
  obtain ⟨d,h₀,s⟩ := other j mj
  obtain ⟨d₀,h,t⟩ := other l ml
  have ca := countable_widths M hK an typ hk expan (G.symmetric j) hj (fun i => body i j) A axes
    (fun i => rows i j) (a := fun i => a i + d) (c := fun i => c i + h₀)
    (fun i hi => (boxes i hi).add s)
  have cb := countable_widths M hK an typ hk expan (G.symmetric l) hl (fun i => body i l) A axes
    (fun i => rows i l) (a := fun i => c i + h) (c := fun i => a i + d₀)
    (fun i hi => ((boxes i hi).add t).swap)
  let recover (z : ℝ × ℝ) := e.symm '' box (z.1-d) (z.2-h)
  apply ((ca.prod cb).image recover).mono
  rintro _ ⟨i,hi,rfl⟩
  refine ⟨(a i+d,c i+h),⟨⟨i,hi,rfl⟩,⟨i,hi,rfl⟩⟩,?_⟩
  simp only [recover,add_sub_cancel_right,← (boxes i hi).image,e.symm_image_image]

theorem countable_shapes (hK : Body K) (an : AnalyticOnNhd ℂ f univ) (typ : FiniteType f)
    (hk : StrictMono m) (expan : UniformExpansion (recentered g q) (pencil U))
    (body : ∀ i j, Body (F.sets i + G.sets j))
    (A : F.idx → BaseContact K) (B : G.idx → BaseContact K)
    (axes : ∀ i, (A i).axis = axis (U (normal i)))
    (rows : ∀ i j, PhysicalRays K f g p q m φ (A i) (B j)
      (F.sets i + {F.shift i}) (G.sets j + {G.shift j}))
    (frame : Framed e F) (other : Framed e G) (wide : Both e G) :
    (range F.sets).Countable := by
  rw [← image_univ]
  obtain ⟨⟨j,hj⟩,⟨l,hl⟩⟩ := wide
  exact countable_shapes_on univ hK an typ hk expan body A B axes rows
    (fun i _ => frame i) univ (fun j _ => other j)
    ⟨⟨j,mem_univ _,hj⟩,⟨l,mem_univ _,hl⟩⟩

end Rectangles
end Matheron.DoubleTilt
