import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Finset
noncomputable section
namespace Matheron.Corner

/-- Contribution of one positive zero to the logarithm of the paired
Hadamard product. Frequencies are in units of the interval spacing. -/
def term (t r : ℝ) := Real.log (1 + (t/r)^2)

private theorem anti (t : ℝ) {a b : ℝ} (p : 0 < a) (h : a ≤ b) :
    term t b ≤ term t a := by
  apply Real.log_le_log (by positivity)
  apply add_le_add_right
  rw [div_pow, div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
    (pow_le_pow_left₀ p.le h 2)

/-- A finite subset of zero branches contributes at most one full
initial logarithm of discrepancy. The bound is independent of both
the number and the pattern of the selected branches. -/
theorem branch_bound (t : ℝ) (S : Finset ℕ) {a b : ℕ → ℝ}
    (ha : ∀ j ∈ S, a j ∈ Set.Icc (j+1 : ℝ) (j+2 : ℝ))
    (hb : ∀ j ∈ S, b j ∈ Set.Icc (j+1 : ℝ) (j+2 : ℝ)) :
    |(∑ j ∈ S, term t (a j)) - ∑ j ∈ S, term t (b j)| ≤ Real.log (1+t^2) := by
  let r (j : ℕ) := term t (j+1)
  have step (j : ℕ) : r (j+1) = term t (j+2) := by
    simp [r, add_assoc, one_add_one_eq_two]
  have dec (j : ℕ) : 0 ≤ r j - r (j+1) := by
    rw [step]
    exact sub_nonneg.mpr (anti t (by positivity) (by linarith))
  have gap (j : ℕ) (hj : j ∈ S) : |term t (a j) - term t (b j)| ≤ r j - r (j+1) := by
    rw [step]
    obtain ⟨la,ua⟩ := ha j hj
    obtain ⟨lb,ub⟩ := hb j hj
    have pos : 0 < (j:ℝ)+1 := by positivity
    have A := anti t pos la
    have B := anti t pos lb
    have C := anti t (pos.trans_le la) ua
    have D := anti t (pos.trans_le lb) ub
    unfold r
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let n := S.sup id + 1
  have sub : S ⊆ range n := fun j hj => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := id) hj))
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ S, |term t (a j) - term t (b j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, (r j - r (j+1)) := sum_le_sum gap
    _ ≤ ∑ j ∈ range n, (r j - r (j+1)) :=
      sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => dec j)
    _ = r 0 - r n := sum_range_sub' r n
    _ ≤ r 0 := sub_le_self _ (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
    _ = _ := by simp [r, term]

end Matheron.Corner
