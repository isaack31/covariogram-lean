import MaxSideChart

/-! The next supporting line on the right gives a vertex of abscissa
strictly between 1 and 3. In the integral case this line has slope -1. -/
open Set Module Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn.MaxSide

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
local notation "Form" => X →ₗ[ℝ] ℝ
variable {S V : Set X} {p q : X}


variable {e : X ≃L[ℝ] P}

private theorem Cart.square (c : Cart S V p q e) (body : Body S)
    (hull : S = convexHull ℝ V) (sym : -S = S) (bd : ∀ z ∈ S, (e z).1 ≤ 1) :
    FourHull S := by
  let D : Set X := {p,q,-p,-q}
  have sub : V ⊆ S := hull.symm ▸ subset_convexHull ℝ V
  have hp := sub c.choice.left
  have hq := sub c.choice.right
  have inside : D ⊆ S := by
    intro w hw
    simp only [D,mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact hp
    · exact hq
    · exact opposite sym hp
    exact opposite sym hq
  have corners : ({-1,1} : Set ℝ) ×ˢ ({-1,1} : Set ℝ) =
      {(1,1),(-1,1),-((1,1) : P),-((-1,1) : P)} := by
    ext ⟨x,y⟩
    simp only [mem_prod,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq,Prod.neg_mk,neg_neg]
    tauto
  have fill : e '' convexHull ℝ D = Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
    rw [← segment_eq_Icc (show (-1:ℝ) ≤ 1 by norm_num),← convexHull_pair,
      ← convexHull_prod,corners]
    change e.toLinearEquiv.toLinearMap '' convexHull ℝ D = _
    rw [LinearMap.image_convexHull]
    change convexHull ℝ (e '' D) = _
    simp only [D,image_insert_eq,image_singleton,map_neg,c.ep,c.eq]
  refine ⟨p,q,Subset.antisymm ?_ (convexHull_min inside body.convex)⟩
  intro z hz
  have lo := bd _ (opposite sym hz)
  rw [map_neg,Prod.fst_neg] at lo
  have mem : e z ∈ e '' convexHull ℝ D := by
    rw [fill]
    exact ⟨⟨by linarith,bd z hz⟩,abs_le.mp (c.strip sym z hz)⟩
  exact e.injective.mem_set_image.mp mem

/-- Only the bounds used by the phase argument, and the supporting
inequality forced by this particular vertex in the integral case. -/
structure Hit (S V : Set X) (e : X ≃L[ℝ] P) (r : X) : Prop where
  mem : r ∈ V
  wide : 1 < (e r).1
  narrow : (e r).1 < 3
  low : (e r).1 - (e r).2 ≤ 2
  high : (e r).2 < 1
  tilt : (e r).1 = 2 → (e r).2 = 0 → ∀ z ∈ S, (e z).1 + (e z).2 ≤ 2

theorem Cart.hit (c : Cart S V p q e) (body : Body S)
    (fin : V.Finite) (hull : S = convexHull ℝ V) (sym : -S = S) (bad : ¬ FourHull S) :
    ∃ r, Hit S V e r := by
  obtain ⟨r,hr,high,m,eq,cap⟩ := c.tilt fin hull sym
  have pos : 0 < m := by
    by_contra! h
    apply bad
    apply c.square body hull sym
    intro z hz
    have le := mul_le_mul_of_nonpos_left (c.support z hz) h
    linarith [cap z hz]
  have wide : 1 < (e r).1 := by
    linarith [mul_lt_mul_of_pos_left high pos]
  have edge : Common S r p := by
    refine normalize (ab e + m • ht e) (b := 1+m) (by linarith) eq ?_ cap
    change (e p).1 + m * (e p).2 = 1 + m
    rw [c.ep]
    simp
  have bound := c.choice.best r hr p c.choice.left edge
  have swap : area r p = -area p r := by unfold area; ring
  have low : (e r).1 - (e r).2 ≤ 2 := by
    apply (mul_le_mul_iff_left₀ c.choice.pos).mp
    linarith [c.pz r]
  refine ⟨r,hr,wide,by linarith,low,high,?_⟩
  intro xr yr z hz
  rw [xr,yr] at eq
  have one : m = 1 := by linarith
  simpa only [one,one_mul,one_add_one_eq_two] using cap z hz

end Matheron.DoubleTilt.Turn.MaxSide
