import RemoveTriangle
import AuxiliaryProduct

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron
open Fibre

/-- All the nontrivial pairs in dimension n have a product display. -/
def AllDirect (n : ℕ) : Prop :=
  ∀ {K L : Set (EuclideanSpace ℝ (Fin n))}, Body K → Body L →
    covariogram K = covariogram L → ¬ Equivalent K L → Direct K L

namespace Fibre

/-- A projection can be transferred through a change of ambient space
that loses only directions in its kernel. The second summand is free
to vary in the kernel of the transferred projection. -/
private theorem transplant {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Set W} {Q : Set V} {r : W →ₗ[ℝ] W} {c : W}
    (i : ∀ x, r (r x) = r x) (m : Mix r P) (h : P = mirror r '' P + {c})
    (D : W →ₗ[ℝ] V) (J : V →ₗ[ℝ] W) (keep : ∀ x, r (J (D x)) = r x)
    (kill : ∀ y ∈ Q, r (J y) = 0) : Direct (D '' P + Q) (D '' P + -Q) := by
  let p := D.comp (r.comp J)
  have pd (x) : p (D x) = D (r x) := congrArg D (keep x)
  have pq (y) (hy : y ∈ Q) : p y = 0 := by
    change D (r (J y)) = 0
    rw [kill y hy,map_zero]
  refine ⟨p,?_,?_,D c,?_⟩
  · intro x
    change p (D (r (J x))) = D (r (J x))
    rw [pd,i]
  · rintro _ ⟨_,⟨a,ha,rfl⟩,b,hb,rfl⟩ _ ⟨_,⟨u,hu,rfl⟩,v,hv,rfl⟩
    refine ⟨_,⟨_,m a ha u hu,rfl⟩,v,hv,?_⟩
    rw [map_add,map_sub,map_sub p,map_add p,map_add p,pq _ hb,pq _ hv,pd,pd,map_sub]
    rw [add_zero,add_zero,add_right_comm]
  · have hp : D '' P = mirror p '' (D '' P) + {D c} := by
      have t := congrArg (fun S => D '' S) h
      change D '' P = D '' (mirror r '' P + {c}) at t
      rw [image_add,image_singleton,image_image] at t
      rw [image_image]
      simpa only [mirror_apply,map_sub,pd] using t
    have hq : mirror p '' Q = -Q := by
      rw [← image_neg_eq_neg]
      apply image_congr
      intro y hy
      simp only [mirror_apply,pq _ hy,sub_zero,zero_sub]
    rw [image_add,hq,add_right_comm,← hp]

variable {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set (X × ℝ)} {B : Set (Y × ℝ)}

/-- Drop the second horizontal factor, preserving the shared coordinate. -/
private def drop (X Y Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    ((X × Y) × ℝ) →ₗ[ℝ] ((X × Z) × ℝ) where
  toFun w := ((w.1.1,0),w.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private theorem restore [FiniteDimensional ℝ X] (a : Source A)
    (h : Direct (fuse A triangle) (fuse A (-triangle))) :
    Direct (fuse A B) (fuse A (-B)) := by
  obtain ⟨r,i,kill,m,c,t⟩ := remove_triangle a h
  have keep (w) : r (drop X Y ℝ (drop X ℝ Y w)) = r w := by
    rw [← sub_eq_zero,← map_sub]
    convert kill (-w.1.2) 0 using 2
    ext <;> simp [drop]
  have zero : ∀ y ∈ right X '' B, r (drop X Y ℝ y) = 0 := by
    rintro _ ⟨u,_,rfl⟩
    exact kill 0 u.2
  have p := transplant i m t (drop X ℝ Y) (drop X Y ℝ) keep zero
  rw [image_image] at p
  rw [fuse_add,fuse_add,image_neg]
  exact p

private def exchange (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ((X × Y) × ℝ) ≃ₗ[ℝ] ((Y × X) × ℝ) :=
  (LinearEquiv.prodComm ℝ X Y).prodCongr (LinearEquiv.refl ℝ ℝ)

private theorem exchange_image (A : Set (X × ℝ)) (B : Set (Y × ℝ)) :
    exchange X Y '' fuse A B = fuse B A := by
  rw [fuse_add,fuse_add,image_add,image_image,image_image,add_comm]
  rfl

private theorem restore_right [FiniteDimensional ℝ Y] (b : Source B)
    (h : Direct (fuse B triangle) (fuse B (-triangle))) :
    Direct (fuse A B) (fuse A (-B)) := by
  apply Direct.flip
  refine (restore (B := A) b h).via (exchange X Y) 0 0 ?_ ?_
  · simpa only [sub_zero] using exchange_image A B
  · have neg : -fuse A (-B) = fuse (-A) B := by
      rw [fuse_add,fuse_add,image_neg,image_neg,neg_add,neg_neg]
    simp only [neg,sub_zero,exchange_image]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [MeasureSpace X] [BorelSpace X] [(volume : Measure X).IsAddHaarMeasure]
    [MeasureSpace Y] [BorelSpace Y] [(volume : Measure Y).IsAddHaarMeasure]

private theorem triangular (a : Source A) (m : Match A triangle)
    (ih : AllDirect (finrank ℝ X + 2)) : Direct (fuse A triangle) (fuse A (-triangle)) := by
  let e : EuclideanSpace ℝ (Fin (finrank ℝ X + 2)) ≃ₗ[ℝ] ((X × ℝ) × ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod, Nat.add_assoc])
  obtain ⟨p,q,eq,bad⟩ := test_pair a triangle_body m e
  apply (ih p q eq bad).via e.symm 0 0
  · simp only [sub_zero,LinearEquiv.image_eq_preimage_symm,LinearEquiv.symm_symm]
  · simp only [sub_zero,LinearEquiv.image_eq_preimage_symm,LinearEquiv.symm_symm]

/-- Classifying just two lower dimensions suffices for a shared line.
Either source may be a graph over its horizontal projection. -/
theorem direct_of_match (a : Source A) (b : Source B) (h : Match A B)
    (ihX : AllDirect (finrank ℝ X + 2)) (ihY : AllDirect (finrank ℝ Y + 2)) :
    Direct (fuse A B) (fuse A (-B)) := by
  have t := triangle_body
  rcases replacement (U := ℝ) a.compact a.convex b.compact b.convex h with u | v
  · exact restore a (triangular a (u _ t.compact t.convex) ihX)
  · exact restore_right b (triangular b (v _ t.compact t.convex) ihY)

end Fibre
end Matheron
