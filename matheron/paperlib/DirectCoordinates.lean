import DirectPair
import SummandRank

open Set
open scoped Pointwise
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L P Q : Set E}

/-- Complementary direction spaces already give a suitable projection,
including when neither summand contains the origin. -/
theorem Direct.of_disjoint (hK : Body K) (sum : K = P+Q) (diff : L = P-Q)
    (disj : Disjoint (directions P) (directions Q)) : Direct K L := by
  have comp : IsCompl (directions P) (directions Q) :=
    ⟨disj,codisjoint_iff.mpr (directions_sup_of_sum hK sum)⟩
  let r := (directions P).projection (directions Q) comp
  have rp (x) (hx : x ∈ P) (y) (hy : y ∈ P) : r (x-y) = x-y :=
    Submodule.projection_apply_of_mem_left comp (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)
  have rq (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) : r (x-y) = 0 :=
    Submodule.projection_apply_of_mem_right comp (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)
  obtain ⟨z,hz⟩ := hK.full.mono interior_subset
  rw [sum] at hz
  obtain ⟨p,hp,q,hq,_⟩ := hz
  let c := (p-q) - mirror r (p+q)
  have lift (x) (hx : x ∈ P) (y) (hy : y ∈ Q) : mirror r (x+y) + c = x-y := by
    have a := rp x hx p hp
    have b := rq y hy q hq
    rw [map_sub] at a b
    have ar : r x = x - p + r p := sub_eq_iff_eq_add.mp a
    have br : r y = r q := sub_eq_zero.mp b
    unfold c
    rw [mirror_apply,mirror_apply,map_add,map_add,ar,br]
    abel
  rw [sum,diff]
  refine ⟨r,fun x => DFunLike.congr_fun (Submodule.isIdempotentElem_projection comp).eq x,
    ?_,c,?_⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨u,hu,v,hv,rfl⟩
    refine ⟨x,hx,v,hv,?_⟩
    change x+v = u+v+r (x+y-(u+v))
    rw [show x+y-(u+v) = (x-u)+(y-v) by abel,map_add,rp _ hx _ hu,rq _ hy _ hv]
    abel
  · rw [add_singleton,image_image]
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨_,⟨x,hx,y,hy,rfl⟩,lift x hx y hy⟩
    · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨x,hx,y,hy,(lift x hx y hy).symm⟩

/-- Product factors are honest convex bodies in complementary subspaces
of the original ambient space. -/
def ProductPair (K L : Set E) : Prop :=
  ∃ (X Y : Submodule ℝ E) (_ : IsCompl X Y) (e : E ≃ₗ[ℝ] (X × Y))
    (A : Set X) (B : Set Y) (s t : X × Y), AsymmetricBody A ∧ AsymmetricBody B ∧
    (fun x => e x - s) '' K = A ×ˢ B ∧ (fun x => e x - t) '' L = A ×ˢ (-B)

theorem Direct.productPair [FiniteDimensional ℝ E] (h : Direct K L)
    (hK : Body K) (bad : ¬ Equivalent K L) : ProductPair K L := by
  obtain ⟨r,i,m,c,w⟩ := h
  have id : IsIdempotentElem r := LinearMap.ext i
  let X := LinearMap.range r
  let Y := LinearMap.ker r
  let f : E →ₗ[ℝ] X := r.rangeRestrict
  let g : E →ₗ[ℝ] Y := (LinearMap.id - r).codRestrict Y (by
    intro x
    change r (x-r x) = 0
    rw [map_sub,i,sub_self])
  have sum (x) : (f x : E) + (g x : E) = x := by change r x + (x-r x) = x; abel
  have inj : Function.Injective (f.prod g) := by
    intro x y he
    have e : f x = f y := congrArg Prod.fst he
    have d : g x = g y := congrArg Prod.snd he
    exact (sum x).symm.trans (by rw [e,d,sum])
  let e := LinearEquiv.ofInjectiveOfFinrankEq (f.prod g) inj (by
    rw [Module.finrank_prod]; exact (LinearMap.finrank_range_add_finrank_ker r).symm)
  let A := f '' K
  let B := g '' K
  have eq : e '' K = A ×ˢ B := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨mem_image_of_mem f hx,mem_image_of_mem g hx⟩
    · rintro ⟨_,_⟩ ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
      refine ⟨_,m x hx y hy,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change r (y+r (x-y)) = r x
        rw [map_add,i,map_sub]; abel
      · change y+r (x-y)-r (y+r (x-y)) = y-r y
        rw [map_add,i]; abel
  have k : (fun x => e x - 0) '' K = A ×ˢ B := by simpa only [sub_zero] using eq
  have l : (fun x => e x - e c) '' L = A ×ˢ (-B) := by
    let d : (X × Y) ≃ₗ[ℝ] (X × Y) :=
      LinearEquiv.prodCongr (LinearEquiv.refl ℝ X) (LinearEquiv.neg ℝ)
    have flip : d '' (A ×ˢ B) = A ×ˢ (-B) := by
      ext z
      rw [d.image_eq_preimage_symm,mem_preimage,mem_prod,mem_prod,mem_neg]
      rfl
    rw [w,add_singleton,image_image,image_image,← flip,← eq,image_image]
    apply Set.image_congr
    intro x _
    rw [map_add,add_sub_cancel_right]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change r (mirror r x) = r x
      rw [mirror_apply,map_sub,map_sub,i]; abel
    · change mirror r x - r (mirror r x) = -(x-r x)
      rw [mirror_apply,map_sub,map_sub,i]; abel
  obtain ⟨a,b⟩ := ProductCoordinates.factors hK bad k l
  exact ⟨X,Y,LinearMap.IsIdempotentElem.isCompl id,e,A,B,0,e c,a,b,k,l⟩

theorem ProductPair.ambiguity [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h : ProductPair K L) : covariogram K = covariogram L ∧ ¬ Equivalent K L := by
  obtain ⟨_,_,_,_,_,_,_,_,a,b,k,l⟩ := h
  have pair := ProductCoordinates.of_images k l
  exact ⟨pair.equal,pair.inequivalent a b⟩

end Matheron
