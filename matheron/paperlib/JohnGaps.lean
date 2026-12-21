import JohnBounds
import Mathlib.Topology.Order.Monotone

/-! The planar contact criterion (Creutz, Lemma 2.1). On each side
of the perpendicular to one contact, take the nearest contact line. -/
open Real Set
noncomputable section
namespace Matheron.FourRays

/-- The order on the two neighbours may be reversed by a reflection. -/
def Aligned (A : Set ℝ) : Prop :=
  ∃ x β γ : ℝ, x ∈ A ∧ Ordered β γ ∧
    ((x+β ∈ A ∧ x-γ ∈ A) ∨ (x-β ∈ A ∧ x+γ ∈ A))

private theorem align_at {A : Set ℝ} {x l r : ℝ}
    (hx : x ∈ A) (hl : l ∈ A) (hr : r ∈ A)
    (L : x-l ≤ π/2) (R : r-x ≤ π/2)
    (u : π+l-r ≤ x-l) (v : π+l-r ≤ r-x) : Aligned A := by
  have a : x+(r-x) ∈ A := by rwa [show x+(r-x) = r by ring]
  have b : x-(x-l) ∈ A := by rwa [sub_sub_cancel]
  rcases le_total (r-x) (x-l) with h|h
  · exact ⟨x,r-x,x-l,hx,⟨by linarith only [v],h,L⟩,Or.inl ⟨a,b⟩⟩
  · exact ⟨x,x-l,r-x,hx,⟨by linarith only [u],h,R⟩,Or.inr ⟨b,a⟩⟩

/-- If the perpendicular is a contact then y and z coincide. This
gives the orthogonal pair with β = γ = π/2. -/
theorem aligned_contacts {A : Set ℝ} (cl : IsClosed A)
    (per : ∀ t ∈ A, t+π ∈ A ∧ t-π ∈ A)
    (near : ∀ a : ℝ, ∃ t ∈ A, |t-a| ≤ π/4) : Aligned A := by
  obtain ⟨x,hx,_⟩ := near 0
  let m := x+π/2
  let L := A ∩ Iic m
  let R := A ∩ Ici m
  have bl : BddAbove L := ⟨m,fun _ h => h.2⟩
  have br : BddBelow R := ⟨m,fun _ h => h.2⟩
  have nl : L.Nonempty := ⟨x,hx,show x ≤ m by unfold m; linarith [pi_pos]⟩
  have nr : R.Nonempty := ⟨x+π,(per x hx).1,show m ≤ x+π by unfold m; linarith [pi_pos]⟩
  let y := sSup L
  let z := sInf R
  have hy : y ∈ L := (cl.inter isClosed_Iic).csSup_mem nl bl
  have hz : z ∈ R := (cl.inter isClosed_Ici).csInf_mem nr br
  have a : y ≤ x+π/2 := hy.2
  have b : x+π/2 ≤ z := hz.2
  have c : z-y ≤ π/2 := by
    obtain ⟨t,ht,dist⟩ := near ((y+z)/2)
    obtain ⟨lower,upper⟩ := abs_le.mp dist
    rcases le_total t m with l|r
    · have low : t ≤ y := le_csSup bl ⟨ht,l⟩
      linarith only [low,lower]
    · have high : z ≤ t := csInf_le br ⟨ht,r⟩
      linarith only [high,upper]
  by_cases h : x+π-z ≤ y-x
  · by_cases g : x+π-z ≤ z-y
    · apply align_at hy.1 hx hz.1 <;> linarith only [a,b,c,h,g]
    · apply align_at hx (per z hz.1).2 hy.1 <;> linarith only [a,b,c,h,g]
  · by_cases g : y-x ≤ z-y
    · apply align_at hz.1 hy.1 (per x hx).1 <;> linarith only [a,b,c,h,g]
    · apply align_at hx (per z hz.1).2 hy.1 <;> linarith only [a,b,c,h,g]

end Matheron.FourRays
