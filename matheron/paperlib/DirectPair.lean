import Mixing
import ProductVolume

open Set
open scoped Pointwise
noncomputable section
namespace Matheron
open Fibre

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {K L : Set V} {A B : Set U}

/-- Keep the component selected by a projection and negate its complement. -/
def mirror (r : V →ₗ[ℝ] V) : V →ₗ[ℝ] V := r - (LinearMap.id - r)

theorem mirror_apply (r : V →ₗ[ℝ] V) (x : V) : mirror r x = r x - (x - r x) := rfl

/-- A direct product description in ambient coordinates. Closure under
mixing makes the two components vary independently in the first body. -/
def Direct (K L : Set V) : Prop :=
  ∃ (r : V →ₗ[ℝ] V), (∀ x, r (r x) = r x) ∧ Mix r K ∧
    ∃ c : V, L = mirror r '' K + {c}

namespace Direct

theorem flip (h : Direct K (-L)) : Direct K L := by
  obtain ⟨r,i,m,c,w⟩ := h
  refine ⟨LinearMap.id-r,?_,m.complement,-c,?_⟩
  · intro x
    simp only [LinearMap.sub_apply,LinearMap.id_apply,map_sub,i]
    abel
  · have eq : mirror (LinearMap.id-r) = -mirror r := by
      apply LinearMap.ext
      intro x
      change mirror _ x = -(mirror r x)
      simp only [mirror_apply,LinearMap.sub_apply,LinearMap.id_apply]
      abel
    calc
      L = -(-L) := (neg_neg _).symm
      _ = _ := by
        rw [w,neg_add,neg_singleton,eq,← image_neg_eq_neg,image_image]
        rfl

theorem via (h : Direct A B) (e : V ≃ₗ[ℝ] U) (s t : U)
    (k : (fun x => e x - s) '' K = A)
    (l : (fun x => e x - t) '' L = B) : Direct K L := by
  obtain ⟨r,i,m,c,w⟩ := h
  let p := e.symm.toLinearMap.comp (r.comp e.toLinearMap)
  have ep (x) : e (p x) = r (e x) := e.apply_symm_apply _
  have em (x) : e (mirror p x) = mirror r (e x) := by
    rw [mirror_apply,mirror_apply,map_sub,map_sub,ep]
  have kx (x) : x ∈ K ↔ e x - s ∈ A := by
    rw [← k]
    have inj : Function.Injective (fun y => e y - s) := fun _ _ he =>
      e.injective (sub_left_inj.mp he)
    exact (inj.mem_set_image (s := K) (a := x)).symm
  refine ⟨p,fun x => e.injective (by rw [ep,ep,i]),?_,e.symm (c+t-mirror r s),?_⟩
  · intro x hx y hy
    rw [kx,map_add,ep,map_sub]
    have g := m _ ((kx x).mp hx) _ ((kx y).mp hy)
    rw [sub_sub_sub_cancel_right] at g
    rwa [add_sub_right_comm]
  · have inj : Function.Injective (fun y => e y - t) := fun _ _ he =>
      e.injective (sub_left_inj.mp he)
    apply Set.image_injective.mpr inj
    rw [l,w,← k,add_singleton,add_singleton,image_image,image_image,image_image,image_image]
    apply Set.image_congr
    intro x _
    rw [map_add,em,e.apply_symm_apply,map_sub]
    abel

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem product (C : Set X) (D : Set Y) : Direct (C ×ˢ D) (C ×ˢ (-D)) := by
  let p := (LinearMap.inl ℝ X Y).comp (LinearMap.fst ℝ X Y)
  refine ⟨p,fun _ => rfl,?_,0,?_⟩
  · intro x hx y hy
    change (y.1+(x.1-y.1),y.2+0) ∈ C ×ˢ D
    simpa using (show (x.1,y.2) ∈ C ×ˢ D from ⟨hx.1,hy.2⟩)
  · have f (z : X × Y) : mirror p z = (z.1,-z.2) := by
      change (z.1-(z.1-z.1),0-(z.2-0)) = _
      simp
    rw [add_singleton]
    simp only [add_zero,image_id']
    ext ⟨x,y⟩
    constructor
    · exact fun h => ⟨(x,-y),⟨h.1,h.2⟩,by simp [f]⟩
    · rintro ⟨z,hz,h⟩
      rw [f] at h
      cases h
      exact ⟨hz.1,by simpa using hz.2⟩

theorem of_product {e : V ≃ₗ[ℝ] (X × Y)} {C : Set X} {D : Set Y} {s t : X × Y}
    (k : (fun x => e x - s) '' K = C ×ˢ D)
    (l : (fun x => e x - t) '' L = C ×ˢ (-D)) : Direct K L :=
  (product C D).via e s t k l

end Direct
end Matheron
