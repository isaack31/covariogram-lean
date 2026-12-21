import LineContacts
import GenericLaws

/-! A repeated section in just one summand suffices for the boundary
test. No face, shift or global family of inscribed copies is supplied. -/
open Set MeasureTheory Filter Module Matheron.Liu
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K P Q : Set E} {hK : Body K}

/-- Once the first slope is chosen, the second frame and its model
section may be chosen freely subject to the generic copy condition. -/
theorem ContactLines.templates (lines : ContactLines hK P Q)
    (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dq : finrank ℝ (directions Q) = 4) (dim : finrank ℝ (commonPlane P Q) = 2)
    (no : ¬ Splits (K-K)) (f : Frame) (proj : ∀ z : E, (f z).1 = 0 ↔ z ∈ directions P) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 →
      let m := b • (unit2 0 + r • unit2 1)
      ∃ x ∈ Prod.fst '' (f '' K),
        (∀ y ∈ Prod.fst '' (f '' K), ⟪m,y⟫ = (frame_body f hK).support 0 m → y = x) ∧
        ∀ p ∈ P, ∀ q ∈ Q, (f (p+q)).1 = x →
        ∀ (e : Frame) (σ : E →ₗ[ℝ] ↥(commonPlane P Q)) (T : Set Y),
        (∀ z : E, (e z).1 = 0 ↔ z ∈ directions Q) → (∀ z : commonPlane P Q, σ z = z) →
        IsCompact T → T.Nonempty → GenericCopies (e '' P) T →
        let C := sectionAt Q (commonPlane P Q) q
        let U := frameFibre e σ '' T + C
        0 < volume.real U → SharedLines C U := by
  filter_upwards [lines f proj] with r hr b nb m
  obtain ⟨x,hx,face,test⟩ := hr b nb
  refine ⟨x,hx,face,?_⟩
  intro p hp q hq pt e σ T ker ret kt nt gen C U area
  have kp : LinearMap.ker (frameBase e) = directions Q := SetLike.ext fun z => ker z
  have kc : IsCompact C := section_compact kq _ _
  have vc : Convex ℝ C := section_convex vq _ _
  have nc : C.Nonempty := ⟨0,by simpa [C,sectionAt] using hq⟩
  have ku : IsCompact U := (kt.image (frameFibre e σ).continuous_of_finiteDimensional).add kc
  obtain ⟨S,hs,copies⟩ := gen.boundary_laws hK sum k v dq dim ker ret kt nt no
  obtain ⟨t,ht⟩ := (dense_of_mem_residual hs).nonempty
  obtain ⟨s,d,data⟩ := copies t ht 1 one_ne_zero
  obtain ⟨plus,minus,_⟩ := data C kc vc nc
  exact (test p hp q hq pt (frameBase e) σ kp ret).shared hK sum k v dq dim kp ret
    kc vc nc ku area (gen.fits k v nt nc σ) plus minus no

end Matheron.Boundary
