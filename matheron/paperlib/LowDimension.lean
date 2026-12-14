import MixedDirections
import SharpCriterion

open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron

variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}

theorem Ambiguous.crossContacts (hn : 2 ≤ n) (amb : Ambiguous K) :
    ∃ A B, CrossContacts K A B := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hK,L,hL,eq,bad⟩ := amb
  exact crossContacts_of_bridge hK hL (Surface.analyticBridge hn hK hL) eq bad

/-- Two independent pairs of normals with all the mixed contacts. -/
theorem Ambiguous.four_independent (hn : 2 ≤ n) (amb : Ambiguous K) :
    ∃ A B, CrossContacts K A B ∧
      ∃ a ∈ A, ∃ d ∈ A, ∃ b ∈ B, ∃ c ∈ B, LinearIndependent ℝ ![d,c,a,b] := by
  obtain ⟨A,B,h⟩ := amb.crossContacts hn
  exact ⟨A,B,h,(h.mixed amb.1).independent⟩

theorem Ambiguous.four_le (hn : 2 ≤ n) (amb : Ambiguous K) : 4 ≤ n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,i⟩ := amb.four_independent hn
  simpa using i.fintype_card_le_finrank

/-- The two- and three-dimensional cases have no metric restriction. -/
theorem uniqueness_of_dim_le_three (hn : 2 ≤ n) (hn' : n ≤ 3) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) : Equivalent K L := by
  by_contra bad
  exact (show ¬ 4 ≤ n by omega) (Ambiguous.four_le hn ⟨hK,L,hL,eq,bad⟩)

/-- The three-dimensional covariogram theorem of Liu, Lu, Sun and Yang.
The proof after the profile comparison uses only linear algebra and contacts. -/
theorem uniqueness_three {P Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Body P) (hQ : Body Q) (eq : covariogram P = covariogram Q) : Equivalent P Q :=
  uniqueness_of_dim_le_three (by decide) le_rfl hP hQ eq

/-- Dimension four is the first dimension admitting an ambiguous body. -/
theorem ambiguity_iff_four_le (hn : 2 ≤ n) :
    (∃ K : Set (EuclideanSpace ℝ (Fin n)), Ambiguous K) ↔ 4 ≤ n := by
  constructor
  · rintro ⟨K,h⟩
    exact h.four_le hn
  · intro hn'
    obtain ⟨x,hx,_⟩ := Products.arbitrarily_close (n-4) (lt_add_one (2 * Real.sqrt 2))
    rw [product_ratios, Nat.sub_add_cancel hn'] at hx
    obtain ⟨K,h,_⟩ := hx
    exact ⟨K,h⟩

end Matheron
