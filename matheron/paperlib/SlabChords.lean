import Oblique
import ChordEnvelope

/-! The two opposed contacts meet the sections at height zero and at
the full scaled width even after the tangential inclination. -/
open Set MeasureTheory Matheron.Boundary
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.ArcChart
open Tangential
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "X₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (X₆ →L[ℝ] ℂ)
local notation "Frame" => (X₆ ≃L[ℝ] (X × Y))

theorem oblique_chords {D : Set X} {K : Set X₆} {e : Frame} (A B : ArcChart)
    (k : Body K) (proj : Prod.fst '' (e '' K) = D) (p : A.p ∈ D) (r : B.p ∈ D)
    {H h l t q C R J : ℝ} (ph : 0 < h) (pl : 0 < l) (v : V) (b : ℂ)
    (mid : A.abscissa B.p = 0) (opp : ∀ y, B.depth y = H - A.depth y)
    (bounds : ∀ x ∈ K, ‖v (x-A.sweepOrigin e) - b * (A.depth (e x).1:ℂ)‖ ≤ J ∧
      ∀ j : Fin 4, |(e x).2 j| ≤ R)
    (env : ∀ y ∈ D, 0 ≤ min (A.depth y/h) (B.depth y/h) ∧
      |A.abscissa y/l| ≤ C * max 1 ((min (A.depth y/h) (B.depth y/h))^q)) :
    ChordChart (A.oblique K e ph pl t v b) (H/h) t q C R J := by
  let S := A.oblique K e ph pl t v b
  have slice (y : X) (hy : y ∈ D) (eq : A.abscissa y = 0) :
      (section5 S.body (A.depth y/h)).Nonempty := by
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := proj.ge hy
    refine ⟨packFive (0,(e x).2),x,hx,?_⟩
    rw [A.obliqueChange_apply,eq,zero_div,mul_zero,sub_zero]
  have far : A.depth B.p = H := by
    have d := opp B.p
    rw [show B.depth B.p = 0 by simp [ArcChart.depth]] at d
    exact (sub_eq_zero.mp d.symm).symm
  obtain ⟨c,cv⟩ := A.oblique_shape K e ph pl t v b k
  refine ⟨c,cv,?_,?_,?_,?_,?_⟩
  · have s := slice _ p (by simp [ArcChart.abscissa,ArcChart.depth])
    rwa [show A.depth A.p = 0 by simp [ArcChart.depth],zero_div] at s
  · exact far ▸ slice _ r mid
  · rintro _ ⟨x,hx,rfl⟩
    rw [A.oblique_exponent]
    exact (bounds x hx).1
  · rintro a y ⟨x,hx,eq⟩
    have hd := env _ (proj.le (mem_image_of_mem Prod.fst (mem_image_of_mem e hx)))
    rw [A.obliqueChange_apply] at eq
    obtain ⟨ea,ey⟩ := Prod.mk.inj eq
    rw [← ea,← ey,packFive_zero,sub_add_cancel,Tangential.depth,← sub_div,← opp]
    exact hd
  rintro a y ⟨x,hx,eq⟩ j
  rw [A.obliqueChange_apply] at eq
  rw [← (Prod.mk.inj eq).2,packFive_succ]
  exact (bounds x hx).2 j

end Matheron.Contact.ArcChart
