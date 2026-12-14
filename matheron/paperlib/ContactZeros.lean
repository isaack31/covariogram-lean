import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Polynomial Set

namespace Matheron.Contact

/-- Two families of nonzero polynomials cannot give a rectangle of
zeros with infinitely many distinct slopes along both axes. -/
theorem no_zero_rectangle {s t : Set ℝ} (hs : s.Infinite) (ht : t.Infinite)
    (p q : ℝ → ℝ[X]) (hp : ∀ i ∈ s, p i ≠ 0) (hq : ∀ j ∈ t, q j ≠ 0)
    (d : ℕ) (bound : ∀ j ∈ t, (q j).natDegree ≤ d) :
    ∃ i ∈ s, ∃ j ∈ t, (p i).eval j * (q j).eval i ≠ 0 := by
  obtain ⟨f, sub, card⟩ := hs.exists_subset_card_eq (d+1)
  have ex : (⋃ i ∈ (f : Set ℝ), {x | (p i).IsRoot x}).Finite :=
    f.finite_toSet.biUnion fun i hi => finite_setOfPred_isRoot (hp i (sub hi))
  obtain ⟨j, hj, hj'⟩ := ht.exists_notMem_finite ex
  by_contra! h
  apply hq j hj
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero f
  · apply degree_le_natDegree.trans_lt
    rw [card]
    exact_mod_cast Nat.lt_succ_of_le (bound j hj)
  · intro i hi
    have ne : eval j (p i) ≠ 0 := fun he =>
      hj' (mem_iUnion₂.mpr ⟨i, hi, he⟩)
    exact (mul_eq_zero.mp (h i (sub hi) j hj)).resolve_left ne

/-- If all the rescaled zeros persist along an injective slope graph,
the original frequencies cannot have arbitrarily tight clusters of
more than d points. The coefficient functions need only prevent a
whole interval of identically zero polynomials. -/
theorem cluster_obstruction {K : Type*} [Field K] (P : ℝ → K[X])
    (d : ℕ) (degree : ∀ t > 0, (P t).natDegree ≤ d)
    (nontrivial : ∀ u v : ℝ, 0 < u → u < v → ∃ t ∈ Ioo u v, P t ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (slope : ℝ → K) (inj : InjOn slope (Ioo a b))
    (radii : Set ℝ)
    (clusters : ∀ c : ℝ, 1 < c → ∃ u > 0, ∃ f : Finset ℝ, d < f.card ∧
      ∀ r ∈ f, r ∈ radii ∧ u ≤ r ∧ r ≤ c*u)
    (zeros : ∀ r ∈ radii, ∀ h ∈ Ioo a b, eval (slope h) (P (r/h)) = 0) : False := by
  have hb := ha.trans hab
  obtain ⟨c, hc, hc'⟩ := exists_between ((one_lt_div ha).mpr hab)
  have cp := zero_lt_one.trans hc
  obtain ⟨u, hu, f, size, hf⟩ := clusters c hc
  have lt : c*u/b < u/a := by
    rw [div_lt_div_iff₀ hb ha]
    rw [mul_right_comm]
    exact (mul_lt_mul_of_pos_right ((lt_div_iff₀ ha).mp hc') hu).trans_eq (mul_comm b u)
  have pos := div_pos (mul_pos cp hu) hb
  obtain ⟨t, ⟨ht, ht'⟩, ne⟩ := nontrivial _ _ pos lt
  have tp := pos.trans ht
  have inside (r : ℝ) (hr : r ∈ f) : r/t ∈ Ioo a b := by
    obtain ⟨_, lo, hi⟩ := hf r hr
    constructor
    · rw [lt_div_iff₀ tp, mul_comm]
      exact ((lt_div_iff₀ ha).mp ht').trans_le lo
    · rw [div_lt_iff₀ tp, mul_comm]
      exact hi.trans_lt ((div_lt_iff₀ hb).mp ht)
  apply ne
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero (v := fun r => slope (r/t)) f ?_ ?_ ?_
  · intro r hr r' hr' e
    exact (div_left_inj₀ tp.ne').mp (inj (inside r hr) (inside r' hr') e)
  · apply degree_le_natDegree.trans_lt
    exact_mod_cast (degree t tp).trans_lt size
  · intro r hr
    obtain ⟨mem, lo, _⟩ := hf r hr
    have h := zeros r mem _ (inside r hr)
    rwa [div_div_eq_mul_div, mul_comm r t, mul_div_cancel_right₀ _ (hu.trans_le lo).ne'] at h

end Matheron.Contact
