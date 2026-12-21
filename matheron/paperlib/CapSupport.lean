import CapCut

open MeasureTheory Set Filter Metric FormalMultilinearSeries
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.SignedCaps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C D F : Set E} {u v w x : E} {h : ℝ}

abbrev H (A : Set E) := supportValue A 0

theorem leH (a : Body A) (u : E) (hx : x ∈ A) : ⟪u,x⟫ ≤ H A u := by
  simpa only [sub_zero] using a.le_support 0 u hx

theorem attain (a : Body A) (u : E) : ∃ x ∈ A, H A u = ⟪u,x⟫ := by
  obtain ⟨x,hx,e,_⟩ := a.max_support 0 u
  exact ⟨x,hx,by simpa only [sub_zero] using e⟩

theorem extH [FiniteDimensional ℝ E] (a : Body A) (b : Body B) (e : ∀ u, H A u = H B u) : A = B := by
  ext x
  constructor
  · intro hx
    by_contra no
    obtain ⟨v,hv⟩ := separate b no
    exact hv.not_ge ((leH a v hx).trans_eq (e v))
  · intro hx
    by_contra no
    obtain ⟨v,hv⟩ := separate a no
    exact hv.not_ge ((leH b v hx).trans_eq (e v).symm)

/-- An upper bound for the support of the symmetric difference. -/
def Bound (A B : Set E) (u : E) (h : ℝ) :=
  (∀ x ∈ A, x ∉ B → ⟪u,x⟫ ≤ h) ∧ (∀ x ∈ B, x ∉ A → ⟪u,x⟫ ≤ h)

theorem Bound.swap (p : Bound A B u h) : Bound B A u h := p.symm

def Selects (F : Set E) (A B : Set E) :=
  ∀ v, ∃ f ∈ F, H A v - H B v = ⟪v,f⟫

end Matheron.SignedCaps
