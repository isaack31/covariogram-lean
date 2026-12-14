import Mathlib.Analysis.InnerProductSpace.Dual
import MixedDirections

open Set
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron

/-! Four independent directions give product coordinates. The analytic
construction of the summands is applied in `MinkowskiSplit`. -/

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "Plane" => ℝ × ℝ

private def coordPair (u v : E₄) : E₄ →ₗ[ℝ] Plane :=
  (innerSL ℝ u).toLinearMap.prod (innerSL ℝ v).toLinearMap

private theorem coordPair_injective {a b c d : E₄} (h : LinearIndependent ℝ ![d,c,a,b]) :
    Function.Injective ((coordPair a d).prod (coordPair b c)) := by
  intro x y he
  change ((⟪a,x⟫,⟪d,x⟫),(⟪b,x⟫,⟪c,x⟫)) = ((⟪a,y⟫,⟪d,y⟫),(⟪b,y⟫,⟪c,y⟫)) at he
  simp only [Prod.mk.injEq] at he
  apply InnerProductSpace.ext_inner_left_basis
    (Module.Basis.mk h (h.span_eq_top_of_card_eq_finrank (by simp)).ge)
  intro j
  simp only [Module.Basis.mk_apply]
  fin_cases j
  · exact he.1.2
  · exact he.2.2
  · exact he.1.1
  · exact he.2.1

variable {K L P Q U V : Set E₄}

/-- With constant projections on the opposite summands, the two sign classes
provide coordinates for a direct product and a reflection of its second factor. -/
theorem CrossContacts.product_four (h : CrossContacts K U V) (hK : Body K)
    (sum : K = P + Q) (diff : L = P - Q)
    (left : ∀ u ∈ U, ∀ x ∈ Q, ∀ y ∈ Q, ⟪u,x⟫ = ⟪u,y⟫)
    (right : ∀ v ∈ V, ∀ x ∈ P, ∀ y ∈ P, ⟪v,x⟫ = ⟪v,y⟫) :
    ∃ (e : E₄ ≃ₗ[ℝ] (Plane × Plane)) (A B : Set Plane) (s t : Plane × Plane),
      (fun x => e x - s) '' K = A ×ˢ B ∧ (fun x => e x - t) '' L = A ×ˢ (-B) := by
  obtain ⟨a,ha,d,hd,b,hb,c,hc,i⟩ := (h.mixed hK).independent
  obtain ⟨z,hz⟩ := hK.full.mono interior_subset
  rw [sum] at hz
  obtain ⟨p,hp,q,hq,_⟩ := hz
  let f := coordPair a d
  let g := coordPair b c
  let e := LinearEquiv.ofInjectiveOfFinrankEq (f.prod g) (coordPair_injective i)
    (by simp [Module.finrank_prod])
  have fq (y) (hy : y ∈ Q) : f y = f q :=
    Prod.ext (left a ha y hy q hq) (left d hd y hy q hq)
  have gp (x) (hx : x ∈ P) : g x = g p :=
    Prod.ext (right b hb x hx p hp) (right c hc x hx p hp)
  have add (x) (hx : x ∈ P) (y) (hy : y ∈ Q) :
      e (x + y) - (f q,g p) = (f x,g y) := by
    change (f (x+y) - f q,g (x+y) - g p) = _
    rw [map_add,map_add,fq _ hy,gp _ hx,add_sub_cancel_right,add_sub_cancel_left]
  have sub (x) (hx : x ∈ P) (y) (hy : y ∈ Q) :
      e (x - y) - (-f q,g p) = (f x,-g y) := by
    change (f (x-y) - -f q,g (x-y) - g p) = _
    rw [map_sub,map_sub,fq _ hy,gp _ hx]
    congr 1 <;> abel
  refine ⟨e, f '' P, g '' Q, (f q,g p), (-f q,g p), ?_, ?_⟩
  · rw [sum]
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      change e (x + y) - (f q,g p) ∈ _
      rw [add x hx y hy]
      exact ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩
    · rintro ⟨_,_⟩ ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
      exact ⟨_,⟨x,hx,y,hy,rfl⟩,add x hx y hy⟩
  · rw [diff]
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      change e (x - y) - (-f q,g p) ∈ _
      rw [sub x hx y hy]
      exact ⟨mem_image_of_mem _ hx, by simpa using mem_image_of_mem g hy⟩
    · rintro ⟨_,v⟩ ⟨⟨x,hx,rfl⟩,hv⟩
      obtain ⟨y,hy,ey⟩ := (show -v ∈ g '' Q from hv)
      exact ⟨_,⟨x,hx,y,hy,rfl⟩,(sub x hx y hy).trans (by rw [ey,neg_neg])⟩

end Matheron
