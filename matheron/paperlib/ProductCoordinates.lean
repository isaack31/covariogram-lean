import Bodies

open Set Metric MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron
variable {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K L : Set E} {e : E ≃ₗ[ℝ] (X × Y)} {A : Set X} {B : Set Y} {s t : X × Y}

/-- Twice a centre of symmetry can be any vector of the factor space. -/
def HasCentre {Z : Type} [AddCommGroup Z] (A : Set Z) : Prop :=
  ∃ c : Z, ∀ x, x ∈ A ↔ c - x ∈ A

/-- Conditions on the factors in product coordinates, with their ordinary
product topology. No Euclidean norm on the product is needed. -/
structure AsymmetricBody {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Set Z) : Prop where
  convex : Convex ℝ A
  compact : IsCompact A
  full : (interior A).Nonempty
  asymmetric : ¬ HasCentre A

/-- Membership in product coordinates, with a different origin for each body. -/
structure ProductCoordinates (K L : Set E) (e : E ≃ₗ[ℝ] (X × Y))
    (A : Set X) (B : Set Y) (s t : X × Y) : Prop where
  first : ∀ x, x ∈ K ↔ (e x).1 - s.1 ∈ A ∧ (e x).2 - s.2 ∈ B
  second : ∀ x, x ∈ L ↔ (e x).1 - t.1 ∈ A ∧ t.2 - (e x).2 ∈ B

namespace ProductCoordinates

theorem of_images (p : (fun x => e x - s) '' K = A ×ˢ B)
    (q : (fun x => e x - t) '' L = A ×ˢ (-B)) : ProductCoordinates K L e A B s t := by
  have inj (v : X × Y) : Function.Injective (fun x => e x - v) :=
    fun _ _ h => e.injective (sub_left_inj.mp h)
  constructor
  · intro x
    have r := (inj s).mem_set_image (a := x) (s := K)
    rw [p] at r
    exact r.symm
  · intro x
    have r := (inj t).mem_set_image (a := x) (s := L)
    rw [q] at r
    simpa only [mem_prod,Prod.fst_sub,Prod.snd_sub,mem_neg,neg_sub] using r.symm

theorem no_centres (p : ProductCoordinates K L e A B s t) (bad : ¬ Equivalent K L) :
    ¬ HasCentre A ∧ ¬ HasCentre B := by
  constructor
  · rintro ⟨c,hc⟩
    apply bad
    refine Or.inr ⟨e.symm (s.1 + t.1 + c, s.2 + t.2),fun x => ?_⟩
    rw [p.first,p.second,map_sub,e.apply_symm_apply,hc ((e x).1 - s.1)]
    simp only [Prod.fst_sub,Prod.snd_sub]
    rw [show s.1 + t.1 + c - (e x).1 - t.1 = c - ((e x).1 - s.1) by abel,
      show t.2 - (s.2 + t.2 - (e x).2) = (e x).2 - s.2 by abel]
  · rintro ⟨c,hc⟩
    apply bad
    refine Or.inl ⟨e.symm (t.1 - s.1, t.2 - s.2 - c),fun x => ?_⟩
    rw [p.first,p.second,map_add,e.apply_symm_apply,hc ((e x).2 - s.2)]
    simp only [Prod.fst_add,Prod.snd_add]
    rw [show (e x).1 + (t.1 - s.1) - t.1 = (e x).1 - s.1 by abel,
      show t.2 - ((e x).2 + (t.2 - s.2 - c)) = c - ((e x).2 - s.2) by abel]

theorem inequivalent (p : ProductCoordinates K L e A B s t)
    (ha : AsymmetricBody A) (hb : AsymmetricBody B) : ¬ Equivalent K L := by
  rcases ha.full.mono interior_subset with ⟨a,ma⟩
  rcases hb.full.mono interior_subset with ⟨b,mb⟩
  rintro (⟨w,hw⟩|⟨w,hw⟩)
  · apply hb.asymmetric
    let c := t.2 - s.2 - (e w).2
    have r (y : Y) (hy : y ∈ B) : c-y ∈ B := by
      have j := hw (e.symm (a+s.1,y+s.2))
      rw [p.first,p.second,map_add,e.apply_symm_apply] at j
      simp only [Prod.fst_add,Prod.snd_add,add_sub_cancel_right] at j
      rw [show c-y = t.2 - (y+s.2+(e w).2) by unfold c; abel]
      exact (j.mp ⟨ma,hy⟩).2
    exact ⟨c,fun y => ⟨r y,fun h => by simpa using r _ h⟩⟩
  · apply ha.asymmetric
    let c := (e w).1 - s.1 - t.1
    have r (x : X) (hx : x ∈ A) : c-x ∈ A := by
      have j := hw (e.symm (x+s.1,b+s.2))
      rw [p.first,p.second,map_sub,e.apply_symm_apply] at j
      simp only [Prod.fst_sub,Prod.snd_sub,add_sub_cancel_right] at j
      rw [show c-x = (e w).1 - (x+s.1) - t.1 by unfold c; abel]
      exact (j.mp ⟨hx,mb⟩).1
    exact ⟨c,fun x => ⟨r x,fun h => by simpa using r _ h⟩⟩

theorem factors [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hK : Body K) (bad : ¬ Equivalent K L)
    (p : (fun x => e x - s) '' K = A ×ˢ B) (q : (fun x => e x - t) '' L = A ×ˢ (-B)) :
    AsymmetricBody A ∧ AsymmetricBody B := by
  have no := (of_images p q).no_centres bad
  let H := e.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.subRight s)
  have f : H '' K = A ×ˢ B := p
  have comp : IsCompact (A ×ˢ B) := f ▸ hK.compact.image H.continuous
  have full : (interior (A ×ˢ B)).Nonempty := by
    rw [← f,← H.image_interior]
    exact hK.full.image H
  have cv : Convex ℝ (A ×ˢ B) := by
    rw [← p]
    simpa only [image_image,sub_eq_add_neg,add_comm (-s),LinearEquiv.coe_coe]
      using (hK.convex.linear_image e.toLinearMap).translate (-s)
  rw [interior_prod_eq] at full
  obtain ⟨⟨a,b⟩,ha,hb⟩ := full
  have l := fst_image_prod A (show B.Nonempty from ⟨b,interior_subset hb⟩)
  have r := snd_image_prod (show A.Nonempty from ⟨a,interior_subset ha⟩) B
  refine ⟨⟨?_,?_,⟨a,ha⟩,no.1⟩,⟨?_,?_,⟨b,hb⟩,no.2⟩⟩
  · exact l ▸ (show Convex ℝ (Prod.fst '' (A ×ˢ B)) from cv.linear_image (LinearMap.fst ℝ X Y))
  · exact l ▸ comp.image continuous_fst
  · exact r ▸ (show Convex ℝ (Prod.snd '' (A ×ˢ B)) from cv.linear_image (LinearMap.snd ℝ X Y))
  · exact r ▸ comp.image continuous_snd

end ProductCoordinates
end Matheron
