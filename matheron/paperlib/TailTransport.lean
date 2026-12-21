import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

/-! Transport on the translated zero grids of a planar polygon.
The obstruction to a turn is a relation in the torus of edge phases.
No assumptions on the order or the rank of this torus are needed. -/
namespace Matheron.DoubleTilt

variable {Γ : Type*} [AddCommGroup Γ] {X Y : Γ} {α : Type*}

/-- The two rows can be joined in one of the first three columns.
The only possible obstruction has equal phase vectors of order two. -/
theorem free_column (nx : X ≠ 0) (good : X + X ≠ 0 ∨ Y ≠ X) (q : ℕ) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 3 ∧
      p • X + q • Y ≠ 0 ∧ p • X + (q + 1) • Y ≠ 0 := by
  by_contra! h
  let A := -(q • Y)
  let B := -((q + 1) • Y)
  have hits (p : ℕ) (l : 1 ≤ p) (u : p ≤ 3) : p • X = A ∨ p • X = B := by
    by_cases e : p • X + q • Y = 0
    · exact Or.inl (eq_neg_of_add_eq_zero_left e)
    exact Or.inr (eq_neg_of_add_eq_zero_left (h p l u e))
  have a : X = A ∨ X = B := by simpa using hits 1 le_rfl (by decide)
  have b : X + X = A ∨ X + X = B := by simpa [two_smul] using hits 2 (by decide) (by decide)
  have c : X + X + X = A ∨ X + X + X = B := by
    simpa [succ_nsmul,two_smul] using hits 3 (by decide) le_rfl
  have ab : X + X ≠ X := fun e => nx (add_right_cancel (e.trans (zero_add X).symm))
  have bc : X + X + X ≠ X + X := fun e => nx (add_left_cancel (e.trans (add_zero _).symm))
  have eq : X + X + X = X := by
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;>
      first | exact c.trans a.symm | exact (bc (c.trans b.symm)).elim | exact (ab (b.trans a.symm)).elim
  have two : X + X = 0 := add_right_cancel (eq.trans (zero_add X).symm)
  have diff : A - B = Y := by unfold A B; rw [succ_nsmul]; abel
  apply good.resolve_left (not_not.mpr two)
  rw [← diff]
  rcases a with a|a <;> rcases b with b|b
  · exact (ab (b.trans a.symm)).elim
  · rw [← a,← b,two,sub_zero]
  · rw [← a,← b,two,zero_sub,neg_eq_of_add_eq_zero_left two]
  · exact (ab (b.trans a.symm)).elim

/-- At each end of a proposed connection, only the terminal turn
needs to avoid the phase subgroup. Intermediate crossings allow a
complex detour. -/
def Turns (X Y : Γ) (c : ℕ → α) (step N : ℕ) : Prop :=
  ∀ q ≥ N, ∀ p : ℕ, 1 ≤ p → p ≤ 3 → p • X + q • Y ≠ 0 →
    p • X + (q + step) • Y ≠ 0 → c q = c (q + step)

def UniformTail (c : ℕ → α) : Prop := ∃ N, ∀ n ≥ N, c n = c N

theorem Turns.uniform {c : ℕ → α} {N : ℕ} (h : Turns X Y c 1 N)
    (nx : X ≠ 0) (good : X + X ≠ 0 ∨ Y ≠ X) : UniformTail c := by
  refine ⟨N,fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n le ih =>
    obtain ⟨p,hp,up,a,b⟩ := free_column nx good n
    exact (h n le p hp up a b).symm.trans ih

theorem Turns.period_two {c : ℕ → α} {N : ℕ} (h : Turns X X c 2 N)
    (nx : X ≠ 0) (two : X + X = 0) (q : ℕ) (hq : N ≤ q) : c q = c (q+2) := by
  have eq : (q+2) • X = q • X := by rw [add_nsmul,two_smul,two,add_zero]
  by_cases z : q • X = 0
  · exact h q hq 1 le_rfl (by decide) (by simpa [z] using nx) (by simpa [eq,z] using nx)
  exact h q hq 2 (by decide) (by decide) (by simpa [two_smul,two] using z) (by simpa [eq,two_smul,two] using z)

end Matheron.DoubleTilt
