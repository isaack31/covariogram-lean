import SharedFive
import ShearProduct

open Set
open scoped Pointwise
namespace Matheron
open Fibre

local notation "E₅" => EuclideanSpace ℝ (Fin 5)
local notation "Plane" => ℝ × ℝ
local notation "Solid" => Plane × ℝ
variable {K L : Set E₅}

theorem swap_product {V X Y : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {K : Set V} {e : V ≃ₗ[ℝ] (X × Y)}
    {A : Set X} {B : Set Y} {s : X × Y}
    (p : (fun x => e x - s) '' K = A ×ˢ B) :
    let r := LinearEquiv.prodComm ℝ X Y
    (fun x => (e.trans r) x - r s) '' K = B ×ˢ A := by
  intro r
  rw [← flip_product,← p,image_image]
  simp [r]

/-- A nontrivial covariogram pair in dimension five consists of a planar
factor and a three-dimensional factor, with one of them reflected.
The common chart is linear and the two translations are independent. -/
theorem classification_five (hK : Body K) (hL : Body L) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔
      ∃ (e : E₅ ≃ₗ[ℝ] (Plane × Solid)) (A : Set Plane) (B : Set Solid) (s t : Plane × Solid),
        AsymmetricBody A ∧ AsymmetricBody B ∧ (fun x => e x - s) '' K = A ×ˢ B ∧
        ((fun x => e x - t) '' L = A ×ˢ (-B) ∨ (fun x => e x - t) '' L = (-A) ×ˢ B) := by
  constructor
  · rintro ⟨eq,bad⟩
    obtain ⟨e,A,B,s,t,a,b,k,m⟩ := shared_five hK hL eq bad
    have h := (match_iff hK hL k m).mpr eq
    have test := replacement (U := ℝ) a.compact a.convex b.compact b.convex h
    have c := triangle_body.compact
    have v := triangle_body.convex
    rcases test with left|right
    · obtain ⟨f,C,D,u,w,p,q⟩ := display_left (prism a (left triangle c v)) k m
      obtain ⟨hc,hd⟩ := ProductCoordinates.factors hK bad p q
      exact ⟨f,C,D,u,w,hc,hd,p,Or.inl q⟩
    · obtain ⟨f,C,D,u,w,p,q⟩ := display_right (prism b (right triangle c v)) k m
      obtain ⟨hc,hd⟩ := ProductCoordinates.factors hK bad p q
      let r := LinearEquiv.prodComm ℝ Solid Plane
      exact ⟨f.trans r,D,C,r u,r w,hd,hc,swap_product p,Or.inr (swap_product q)⟩
  · rintro ⟨e,A,B,s,t,a,b,p,q|q⟩
    · have h := ProductCoordinates.of_images p q
      exact ⟨h.equal,h.inequivalent a b⟩
    · have h := ProductCoordinates.of_images (swap_product p) (swap_product q)
      exact ⟨h.equal,h.inequivalent b a⟩

/-- Single-body characterization. No partner or chart is assumed. -/
theorem ambiguous_five_iff (hK : Body K) :
    Ambiguous K ↔ ∃ (e : E₅ ≃ₗ[ℝ] (Plane × Solid)) (A : Set Plane) (B : Set Solid)
      (s : Plane × Solid), AsymmetricBody A ∧ AsymmetricBody B ∧
      (fun x => e x - s) '' K = A ×ˢ B := by
  constructor
  · rintro ⟨_,L,hL,hg,bad⟩
    obtain ⟨e,A,B,s,_,a,b,p,_⟩ := (classification_five hK hL).mp ⟨hg,bad⟩
    exact ⟨e,A,B,s,a,b,p⟩
  · rintro ⟨e,A,B,s,a,b,p⟩
    exact ambiguous_of_product hK a b p

end Matheron
