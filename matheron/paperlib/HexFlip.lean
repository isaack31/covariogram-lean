import PolygonSide

/-! The involution exchanging the two adjacent normals of the
normalized hexagon also exchanges the corresponding coordinate frames. -/
open Set Matheron.Liu
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ

private def reflection : P ≃L[ℝ] P :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ((-p.1 + 3*p.2)/2,(p.1+p.2)/2)
      invFun := fun p => ((-p.1 + 3*p.2)/2,(p.1+p.2)/2)
      left_inv := by intro p; ext <;> dsimp <;> ring
      right_inv := by intro p; ext <;> dsimp <;> ring
      map_add' := by intro p q; ext <;> simp <;> ring
      map_smul' := by intro c p; ext <;> simp [smul_eq_mul] <;> ring }

private theorem reflection_hex : reflection '' hex = hex := by
  have maps : MapsTo reflection hex hex := by
    rintro ⟨x,y⟩ ⟨h,k⟩
    change |y| ≤ 1 at h
    change |x| + |y| ≤ 2 at k
    have a := abs_le.mp ((abs_add_le x y).trans k)
    have b := abs_le.mp ((abs_sub x y).trans k)
    have c := abs_le.mp h
    change |(x+y)/2| ≤ 1 ∧ |(-x+3*y)/2| + |(x+y)/2| ≤ 2
    constructor
    · rw [abs_le]
      constructor <;> linarith
    rw [abs_eq_max_neg,abs_eq_max_neg,max_def,max_def]
    split_ifs <;> linarith
  refine Subset.antisymm (image_subset_iff.mpr maps) ?_
  intro p hp
  exact ⟨reflection p,maps hp,reflection.apply_symm_apply p⟩

theorem SideFrame.flip {S : Set X} {e : X ≃L[ℝ] P} {u v : X}
    (f : SideFrame S e u v) (body : Body S) (shape : e '' S = hex) :
    ∃ e' : X ≃L[ℝ] P,
      SideFrame S e' ((-(1/2:ℝ)) • u + (3/2:ℝ) • v) ((1/2:ℝ) • u + (1/2:ℝ) • v) ∧
      e' '' S = hex := by
  let e' := e.trans reflection
  let w := (1/2:ℝ) • u + (1/2:ℝ) • v
  have new_shape : e' '' S = hex := by
    have eq : e' '' S = reflection '' (e '' S) := by rw [image_image]; rfl
    rw [eq,shape,reflection_hex]
  have snd (x : X) : (e' x).2 = ⟪w,x⟫ := by
    change ((e x).1 + (e x).2)/2 = _
    rw [f.first,f.second]
    unfold w
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    ring
  have bound (z : P) (hz : z ∈ e' '' S) : |z.2| ≤ 1 := by
    rw [new_shape] at hz
    exact hz.1
  have top (x : ℝ) : (x,1) ∈ e' '' S ↔ |x| ≤ 1 := by
    rw [new_shape]
    change |(1:ℝ)| ≤ 1 ∧ |x| + |(1:ℝ)| ≤ 2 ↔ |x| ≤ 1
    rw [abs_one]
    exact ⟨fun h => by linarith [h.2],fun h => ⟨le_rfl,by linarith⟩⟩
  refine ⟨e',⟨?_,snd,?_,bound,top⟩,new_shape⟩
  · intro x
    change (-(e x).1 + 3*(e x).2)/2 = _
    rw [f.first,f.second,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    ring
  change supportValue S 0 w = 1
  apply le_antisymm
  · obtain ⟨x,hx,eq,_⟩ := body.max_support 0 w
    rw [eq,sub_zero,← snd]
    exact (abs_le.mp (bound _ (mem_image_of_mem e' hx))).2
  obtain ⟨x,hx,eq⟩ := (top 0).mpr (by norm_num)
  have low := body.le_support 0 w hx
  rw [sub_zero,← snd,eq] at low
  exact low

end Matheron.DoubleTilt.Turn
