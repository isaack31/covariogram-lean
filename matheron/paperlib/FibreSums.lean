import Mixing
import ProductCoordinates
import VerticalSlices

open Set
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem centre_of_map {P : Set V} {f : V →ₗ[ℝ] F} (h : HasCentre P) :
    HasCentre (f '' P) := by
  obtain ⟨c,hc⟩ := h
  have one (x : F) (hx : x ∈ f '' P) : f c - x ∈ f '' P := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact ⟨_,(hc p).mp hp,map_sub f c p⟩
  exact ⟨f c,fun x => ⟨one x,fun h => sub_sub_cancel (f c) x ▸ one _ h⟩⟩

omit [NormedSpace ℝ V] in
theorem centre_of_closed {P : Set V} (c : V) (h : ∀ x ∈ P, c-x ∈ P) : HasCentre P :=
  ⟨c,fun x => ⟨h x,fun hx => sub_sub_cancel c x ▸ h _ hx⟩⟩

theorem no_centre_image {P : Set V} (h : ¬ HasCentre P)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (e : V ≃ₗ[ℝ] G)
    (f : V →ₗ[ℝ] F) (j : F →ₗ[ℝ] G) (a : G) (ha : ∀ x ∈ P, e x = j (f x) + a) :
    ¬ HasCentre (f '' P) := by
  rintro ⟨c,hc⟩
  apply h
  apply centre_of_closed (e.symm (j c+a+a))
  intro x hx
  obtain ⟨y,hy,eq⟩ := (hc (f x)).mp (mem_image_of_mem f hx)
  have he : e.symm (j c+a+a) - x = y := by
    apply e.injective
    rw [map_sub,e.apply_symm_apply,ha _ hx,ha _ hy,eq,map_sub]
    abel
  rwa [he]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K L : Set E}

/-- A translation would centre the second summand, a point reflection
would centre the first. -/
theorem sum_bad {A B : Set V} (e : E ≃ₗ[ℝ] V)
    (ha : IsCompact A) (va : Convex ℝ A) (na : ¬ HasCentre A)
    (hb : IsCompact B) (vb : Convex ℝ B) (nb : ¬ HasCentre B)
    (k : e '' K = A + B) (l : e '' L = A + (-B)) : ¬ Equivalent K L := by
  have ne {C : Set V} (n : ¬ HasCentre C) : C.Nonempty := by
    by_contra! h
    exact n ⟨0,fun _ => by simp [h]⟩
  rintro (⟨c,hc⟩|⟨c,hc⟩)
  · apply nb
    apply centre_of_closed (-e c)
    intro x hx
    have H : x + e c ∈ -B := by
      refine cancel_subset (C := {x+e c}) hb.neg vb.neg ha (ne na) ?_ (mem_singleton _)
      rintro _ ⟨v,hv,y,hy,rfl⟩
      obtain ⟨u,hu,eq⟩ := (show y+x ∈ e '' K from k.symm ▸ ⟨_,hy,_,hx,rfl⟩)
      rw [mem_singleton_iff.mp hv,add_comm (-B),← l]
      exact ⟨u+c,(hc u).mp hu,by rw [map_add,eq]; abel⟩
    change -(x+e c) ∈ B at H
    rwa [show -e c - x = -(x+e c) by abel]
  · apply na
    apply centre_of_closed (e c)
    intro x hx
    refine cancel_subset (C := {e c - x}) ha va hb.neg (ne nb).neg ?_ (mem_singleton _)
    rintro _ ⟨v,hv,y,hy,rfl⟩
    obtain ⟨u,hu,eq⟩ := (show x + -y ∈ e '' K from k.symm ▸ ⟨_,hx,_,hy,rfl⟩)
    rw [mem_singleton_iff.mp hv,← l]
    exact ⟨c-u,(hc u).mp hu,by rw [map_sub,eq]; abel⟩

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def left (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    X × ℝ →ₗ[ℝ] (X × Y) × ℝ where
  toFun p := ((p.1,0),p.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def right (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Y × ℝ →ₗ[ℝ] (X × Y) × ℝ where
  toFun p := ((0,p.1),p.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem fuse_add (A : Set (X × ℝ)) (B : Set (Y × ℝ)) :
    fuse A B = left Y '' A + right X '' B := by
  ext ⟨⟨x,y⟩,z⟩
  constructor
  · rintro ⟨u,hu,v,hv,e⟩
    change u+v = z at e
    exact ⟨_,⟨(x,u),hu,rfl⟩,_,⟨(y,v),hv,rfl⟩,by simp [left,right,e]⟩
  · rintro ⟨_,⟨⟨a,u⟩,ha,rfl⟩,_,⟨⟨b,v⟩,hb,rfl⟩,e⟩
    have eq : ((a,b),u+v) = ((x,y),z) := by simpa [left,right] using e
    cases eq
    exact ⟨u,ha,v,hb,rfl⟩

/-- Only the horizontal projection needs interior. -/
structure Source (A : Set (X × ℝ)) : Prop where
  compact : IsCompact A
  convex : Convex ℝ A
  full : (interior (Prod.fst '' A)).Nonempty
  asymmetric : ¬ HasCentre A

end Matheron.Fibre
