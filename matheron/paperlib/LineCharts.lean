import SummandRank
import FibreSums

open Set Module
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Fibre

variable {E X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K L P Q : Set E} {A : Set (X × ℝ)} {B : Set (Y × ℝ)}
local notation "Space" => (X × Y) × ℝ

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem projections (full : (interior (fuse A B)).Nonempty) :
    (interior (Prod.fst '' A)).Nonempty ∧ (interior (Prod.fst '' B)).Nonempty := by
  have h := (full.image Prod.fst).mono (isOpenMap_fst.image_interior_subset _)
  constructor
  · apply (h.image Prod.fst).mono
    apply (isOpenMap_fst.image_interior_subset _).trans
    apply interior_mono
    rintro _ ⟨_,⟨⟨⟨x,y⟩,z⟩,⟨u,hu,v,hv,_⟩,rfl⟩,rfl⟩
    exact ⟨(x,u),hu,rfl⟩
  · apply (h.image Prod.snd).mono
    apply (isOpenMap_snd.image_interior_subset _).trans
    apply interior_mono
    rintro _ ⟨_,⟨⟨⟨x,y⟩,z⟩,⟨u,hu,v,hv,_⟩,rfl⟩,rfl⟩
    exact ⟨(y,v),hv,rfl⟩

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ E] in
private theorem charts (sum : K = P+Q) (diff : L = P-Q) (f : E →ₗ[ℝ] X) (g : E →ₗ[ℝ] Y)
    (z : E →ₗ[ℝ] ℝ) (i : Function.Injective ((f.prod g).prod z))
    (dim : finrank ℝ E = finrank ℝ Space) (p q : E) (gp : ∀ x ∈ P, g x = g p) (fq : ∀ y ∈ Q, f y = f q) :
    let e := LinearEquiv.ofInjectiveOfFinrankEq ((f.prod g).prod z) i dim
    let C := f.prod z '' P
    let D := g.prod z '' Q
    (fun x => e x - ((f q,g p),0)) '' K = fuse C D ∧
    (fun x => e x - ((-f q,g p),0)) '' L = fuse C (-D) := by
  intro e C D
  have add (x) (hx : x ∈ P) (y) (hy : y ∈ Q) :
      e (x+y) - ((f q,g p),0) = left Y (f.prod z x) + right X (g.prod z y) := by
    change ((f (x+y)-f q,g (x+y)-g p),z (x+y)-0) = ((f x+0,0+g y),z x+z y)
    simp [map_add,fq _ hy,gp _ hx]
  have sub (x) (hx : x ∈ P) (y) (hy : y ∈ Q) :
      e (x-y) - ((-f q,g p),0) = left Y (f.prod z x) - right X (g.prod z y) := by
    change ((f (x-y)- -f q,g (x-y)-g p),z (x-y)-0) = ((f x-0,0-g y),z x-z y)
    simp [map_sub,fq _ hy,gp _ hx]
  rw [sum,diff,fuse_add,fuse_add,image_neg,← sub_eq_add_neg]
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,(add x hx y hy).symm⟩
    · rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,y,hy,rfl⟩,add x hx y hy⟩
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,(sub x hx y hy).symm⟩
    · rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,y,hy,rfl⟩,sub x hx y hy⟩

/-- Coordinate form of any sum/difference pair with one shared coordinate.
The two constant horizontal components may be nonzero. -/
theorem line_charts (hK : Body K) (sum : K = P+Q) (diff : L = P-Q)
    (a : IsCompact P ∧ Convex ℝ P ∧ ¬ HasCentre P) (b : IsCompact Q ∧ Convex ℝ Q ∧ ¬ HasCentre Q)
    (f : E →ₗ[ℝ] X) (g : E →ₗ[ℝ] Y) (z : E →ₗ[ℝ] ℝ)
    (iz : Function.Injective ((f.prod g).prod z)) (dim : finrank ℝ E = finrank ℝ Space)
    (leftConst : ∀ x ∈ Q, ∀ y ∈ Q, f x = f y) (rightConst : ∀ x ∈ P, ∀ y ∈ P, g x = g y) :
    ∃ (e : E ≃ₗ[ℝ] Space) (A : Set (X × ℝ)) (B : Set (Y × ℝ)) (s t : Space),
      Source A ∧ Source B ∧ (fun x => e x - s) '' K = fuse A B ∧
        (fun x => e x - t) '' L = fuse A (-B) := by
  obtain ⟨ca,va,na⟩ := a
  obtain ⟨cb,vb,nb⟩ := b
  obtain ⟨w,hw⟩ := hK.full.mono interior_subset
  rw [sum] at hw
  obtain ⟨p,hp,q,hq,_⟩ := hw
  let e := LinearEquiv.ofInjectiveOfFinrankEq ((f.prod g).prod z) iz dim
  have fq (y) (hy : y ∈ Q) := leftConst y hy q hq
  have gp (x) (hx : x ∈ P) := rightConst x hx p hp
  obtain ⟨k,m⟩ := charts sum diff f g z iz dim p q gp fq
  let H := e.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.subRight ((f q,g p),0))
  have full : (interior (H '' K)).Nonempty := by rw [← H.image_interior]; exact hK.full.image H
  have h : H '' K = fuse (f.prod z '' P) (g.prod z '' Q) := k
  rw [h] at full
  obtain ⟨p1,p2⟩ := projections full
  refine ⟨e,_,_,_,_,⟨ca.image (f.prod z).continuous_of_finiteDimensional,va.linear_image _,p1,?_⟩,
    ⟨cb.image (g.prod z).continuous_of_finiteDimensional,vb.linear_image _,p2,?_⟩,k,m⟩
  · apply no_centre_image na e _ (left Y) ((0,g p),0)
    intro x hx
    change ((f x,g x),z x) = ((f x+0,0+g p),z x+0)
    simp [gp x hx]
  · apply no_centre_image nb e _ (right X) ((f q,0),0)
    intro y hy
    change ((f y,g y),z y) = ((0+f q,g y+0),z y+0)
    simp [fq y hy]

end Matheron.Fibre
