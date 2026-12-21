import RodCancellation
import FourSummands

/-! If neither family consists entirely of points, the four-vertex
test leaves just two transverse segment shapes opposite one fixed
full rectangle. No choice of a common frame is assumed. -/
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

private theorem common_frame (grid : CentredGrid F G) (pairs : FourPairs F G)
    (extent : ¬ F.Points) (law : SectionControl F J) (inside : InteriorSide G)
    (varies : F.Fixed → FixedCase F G)
    (hK : Body K) (hk : StrictMono m)
    (af : AnalyticOnNhd ℂ f univ) (tf : FiniteType f)
    (ag : AnalyticOnNhd ℂ g univ) (tg : FiniteType g)
    {W : X →L[ℝ] E} (uf : UniformExpansion (recentered f p) (pencil W))
    (ug : UniformExpansion (recentered g q) (pencil U))
    (A : F.idx → BaseContact K) (B : G.idx → BaseContact K)
    (ea : ∀ i, (A i).axis = axis (U (normal i)))
    (eb : ∀ j, (B j).axis = axis (W (normal j)))
    (rows : ∀ i j, PhysicalRays K f g p q m φ (A i) (B j)
      (F.sets i + {F.shift i}) (G.sets j + {G.shift j})) :
    ∃ e : Frame, Framed e F ∧ Framed e G := by
  obtain ⟨j,hj⟩ := inside.some
  have full : Body (G.sets j) := ⟨(G.shape j).convex,(G.shape j).isCompact,hj⟩
  have four := pairs.swap.left extent
  obtain ⟨e,_,_,s⟩ := frame_of_four full (G.symmetric j) (four j)
  have fbox := framed_opposite grid pairs full s
  refine ⟨e,fbox,?_⟩
  by_cases all : ∀ i, ¬ (interior (F.sets i)).Nonempty
  case neg =>
    obtain ⟨i,hi⟩ := not_forall.mp all
    obtain ⟨_,_,u⟩ := fbox i
    exact framed_opposite grid.swap pairs.swap
      ⟨(F.shape i).convex,(F.shape i).isCompact,not_not.mp hi⟩ u
  have nf : ¬ F.Fixed := by
    intro h
    obtain ⟨i,hi⟩ := not_forall.mp extent
    exact all i ((varies h).solid_of_four grid pairs i hi).full
  have pos (d : Frame) : 0 < (G.shape j).innerSupportFun (direction d) := by
    rw [support_eq]
    exact (panel_axis full (G.symmetric j) (direction_ne d)).1
  have few : (range F.sets).Countable := by
    rw [← image_univ]
    refine countable_shapes_on univ hK af tf hk ug grid.body A B ea rows
      (fun i _ => fbox i) {j} ?_ ⟨⟨j,rfl,pos e⟩,⟨j,rfl,pos _⟩⟩
    rintro _ rfl
    exact ⟨_,_,s⟩
  have two := two_segments law few nf fbox all
  have good := aligned_full grid pairs four two
  obtain ⟨i,hi⟩ := wide_of_variation law few nf fbox
  obtain ⟨k,hk'⟩ := wide_of_variation law few nf fbox.swap
  have fewFull : (G.sets '' {l | (interior (G.sets l)).Nonempty}).Countable :=
    countable_shapes_on _ hK ag tg hk uf grid.swap.body B A eb (fun l n => (rows n l).flip)
      good univ (fun n _ => fbox n) ⟨⟨i,mem_univ _,hi⟩,⟨k,mem_univ _,hk'⟩⟩
  obtain ⟨l,_,hl⟩ := inside.uncountable_shape fewFull
  have repeatG : G.Repeats := ⟨l,fun fin => hl fin.countable⟩
  intro t
  exact good t (full_of_comparable grid (F.repeats_of_countable few) all two
    (l := t) (.inl repeatG) hj s)

/-- This alternative separates the all-point exception from the
remaining nonzero configuration. -/
def FourOutcome (F : Family I) (G : Family J) :=
  F.Points ∨ G.Points ∨ ∃ e : Frame, LastBox e F G ∨ LastBox e G F

end Rectangles
open Rectangles

theorem RayGrid.four_outcome (ray : RayGrid K f g p q m φ F G)
    (hK : Body K) (fac : Factorization K L f g) (hk : StrictMono m)
    (uf : UniformExpansion (recentered f p) (pencil (second φ)))
    (ug : UniformExpansion (recentered g q) (pencil (first φ)))
    (grid : CentredGrid F G) (cases : RemainingCases F G) (inside : InteriorAlternative F G)
    (left : SectionControl F J) (right : SectionControl G I)
    (pairs : FourPairs F G) : FourOutcome F G := by
  by_cases f0 : F.Points
  · exact .inl f0
  by_cases g0 : G.Points
  · exact .inr (.inl g0)
  have same : ∃ e : Frame, Framed e F ∧ Framed e G := by
    obtain ⟨a,b,ea,eb,r⟩ := ray
    rcases inside.either with h|h
    · have gf (g : G.Fixed) : FixedCase G F := by
        rcases cases with c|c|c
        · exact (c.varies g).elim
        · exact c
        exact (c.2.1 g).elim
      obtain ⟨e,t,u⟩ := common_frame grid.swap pairs.swap g0 right h gf hK hk
        fac.analyticB fac.typeB fac.analyticA fac.typeA ug uf b a eb ea
        (fun j i => (r i j).flip)
      exact ⟨e,u,t⟩
    have ff (f : F.Fixed) : FixedCase F G := by
      rcases cases with c|c|c
      · exact c
      · exact (c.varies f).elim
      exact (c.1 f).elim
    exact common_frame grid pairs f0 left h ff hK hk fac.analyticA fac.typeA
      fac.analyticB fac.typeB uf ug a b ea eb r
  obtain ⟨e,s,t⟩ := same
  exact .inr (.inr ⟨e,ray.rectangles hK fac hk uf ug grid cases inside left right e s t⟩)

end Matheron.DoubleTilt
