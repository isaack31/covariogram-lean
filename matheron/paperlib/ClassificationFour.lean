import MinkowskiSplit
import ProductVolume

open Set
open scoped Pointwise
namespace Matheron
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "Plane" => ℝ × ℝ

/-- Two full-dimensional compact convex sets in dimension four form a
nontrivial covariogram pair precisely when a single linear change of
coordinates and two translations exhibit two asymmetric planar factors,
one of which is reflected in the second body. -/
theorem classification_four {K L : Set E₄} (hK : Body K) (hL : Body L) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔
      ∃ (e : E₄ ≃ₗ[ℝ] (Plane × Plane)) (A B : Set Plane) (s t : Plane × Plane),
        AsymmetricBody A ∧ AsymmetricBody B ∧
        (fun x => e x - s) '' K = A ×ˢ B ∧ (fun x => e x - t) '' L = A ×ˢ (-B) := by
  constructor
  · rintro ⟨eq,bad⟩
    obtain ⟨e,A,B,s,t,p,q⟩ := product_four hK hL eq bad
    obtain ⟨ha,hb⟩ := ProductCoordinates.factors hK bad p q
    exact ⟨e,A,B,s,t,ha,hb,p,q⟩
  · rintro ⟨e,A,B,s,t,ha,hb,p,q⟩
    have pair := ProductCoordinates.of_images p q
    exact ⟨pair.equal,pair.inequivalent ha hb⟩

/-- Reflecting one asymmetric factor produces a nontrivial partner. -/
theorem ambiguous_of_product {E X Y : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hK : Body K) {e : E ≃ₗ[ℝ] (X × Y)} {A : Set X} {B : Set Y} {s : X × Y}
    (a : AsymmetricBody A) (b : AsymmetricBody B)
    (p : (fun x => e x - s) '' K = A ×ˢ B) : Ambiguous K := by
  let R : (X × Y) ≃ₗ[ℝ] (X × Y) :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) (LinearEquiv.neg ℝ)
  let f := (e.trans R).trans e.symm
  let H := f.toContinuousLinearEquiv.toHomeomorph
  have hL : Body (f '' K) := by
    refine ⟨hK.convex.linear_image f.toLinearMap,hK.compact.image H.continuous,?_⟩
    exact H.image_interior K ▸ hK.full.image H
  have image : (fun x => e x - R s) '' (f '' K) = A ×ˢ (-B) := by
    have flip : R '' (A ×ˢ B) = A ×ˢ (-B) := by
      ext z
      rw [R.image_eq_preimage_symm,mem_preimage,mem_prod,mem_prod,mem_neg]
      rfl
    rw [← flip,← p,image_image,image_image]
    apply Set.image_congr
    intro x _
    change e (e.symm (R (e x))) - R s = R (e x - s)
    rw [map_sub,e.apply_symm_apply]
  have pair := ProductCoordinates.of_images p image
  exact ⟨hK,_,hL,pair.equal,pair.inequivalent a b⟩

/-- Classification for a single body. Only the first set and its product
coordinates are given in the reverse implication. -/
theorem ambiguous_four_iff {K : Set E₄} (hK : Body K) :
    Ambiguous K ↔ ∃ (e : E₄ ≃ₗ[ℝ] (Plane × Plane)) (A B : Set Plane) (s : Plane × Plane),
      AsymmetricBody A ∧ AsymmetricBody B ∧ (fun x => e x - s) '' K = A ×ˢ B := by
  constructor
  · rintro ⟨_,L,hL,hg,bad⟩
    obtain ⟨e,A,B,s,_,a,b,p,_⟩ := (classification_four hK hL).mp ⟨hg,bad⟩
    exact ⟨e,A,B,s,a,b,p⟩
  · rintro ⟨e,A,B,s,a,b,p⟩
    exact ambiguous_of_product hK a b p

end Matheron
