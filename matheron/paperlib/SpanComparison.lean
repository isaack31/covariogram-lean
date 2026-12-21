import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A comparison of the two one-sided supporting slopes on a segment
gives the comparison of the total increments. No differentiability or
measurable choice of supports is needed. -/
open Set
noncomputable section
namespace Matheron.Contact.Facet

def LowerLine (f : ℝ → ℝ) (x m : ℝ) : Prop :=
  ∀ y, (y-x)*m ≤ f y - f x

theorem compare_increments (f g : ℝ → ℝ) (c : ℝ) (pc : 0 ≤ c)
    (bounds : ∀ t ∈ Icc (0:ℝ) 1, ∃ u v, LowerLine f t u ∧ LowerLine g t v ∧ v ≤ c*u) :
    g 1 - g 0 ≤ c * (f 1 - f 0) := by
  choose! u v fu gv cmp using bounds
  by_contra! h
  obtain ⟨N,hN⟩ := exists_nat_gt
    (max (0:ℝ) ((v 1 - v 0) / (g 1 - g 0 - c * (f 1 - f 0))))
  have pos := (le_max_left _ _).trans_lt hN
  have large := (div_lt_iff₀ (sub_pos.mpr h)).mp ((le_max_right _ _).trans_lt hN)
  let t (j : ℕ) := (j:ℝ) / N
  have mem (j : ℕ) (hj : j ≤ N) : t j ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold t; positivity,(div_le_one pos).mpr (by exact_mod_cast hj)⟩
  have step (j : ℕ) (hj : j ≤ N) :
      N * (g (t j) - g 0 - c * (f (t j) - f 0)) ≤ v (t j) - v 0 := by
    induction j with
    | zero => simp [t]
    | succ i ih =>
      have hi := (Nat.le_succ i).trans hj
      have l := mul_le_mul_of_nonneg_left (fu _ (mem i hi) (t (i+1))) pos.le
      have r := mul_le_mul_of_nonneg_left (gv _ (mem (i+1) hj) (t i)) pos.le
      have e : N * (t (i+1) - t i) = (1:ℝ) := by
        unfold t
        push_cast
        rw [← sub_div,add_sub_cancel_left,mul_div_cancel₀ _ pos.ne']
      rw [← mul_assoc,e,one_mul] at l
      rw [← mul_assoc,← neg_sub (t (i+1)) (t i),mul_neg,e,neg_one_mul] at r
      linarith only [ih hi,r,cmp _ (mem i hi),mul_le_mul_of_nonneg_left l pc]
  have z := step N le_rfl
  rw [show t N = 1 from div_self pos.ne'] at z
  exact large.not_ge z

end Matheron.Contact.Facet
