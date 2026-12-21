import NormalTail

/-! Overlapping two-step intervals force a constant choice on each parity. -/
open Filter
namespace Matheron.DoubleTilt.Turn
variable {P Q : ℕ → Prop}

theorem parity_tail (step : ∀ᶠ n in atTop, (P n ∧ P (n+2)) ∨ (Q n ∧ Q (n+2)))
    (non : ∀ᶠ n in atTop, ¬ (P n ∧ Q n)) :
    ((∀ᶠ j in atTop, P (2*j)) ∨ (∀ᶠ j in atTop, Q (2*j))) ∧
    ((∀ᶠ j in atTop, P (2*j+1)) ∨ (∀ᶠ j in atTop, Q (2*j+1))) := by
  obtain ⟨N,after⟩ := eventually_atTop.mp (step.and non)
  have fixed (d : ℕ) : (∀ᶠ j in atTop, P (2*j+d)) ∨ (∀ᶠ j in atTop, Q (2*j+d)) := by
    have chain (j : ℕ) (hj : N ≤ j) :
        (P (2*N+d) → P (2*j+d)) ∧ (Q (2*N+d) → Q (2*j+d)) := by
      induction j, hj using Nat.le_induction with
      | base => exact ⟨id,id⟩
      | succ i hi ih =>
        obtain ⟨h,no⟩ := after (2*i+d) (by omega)
        rw [show 2*(i+1)+d = 2*i+d+2 by omega]
        rcases h with p|q
        · exact ⟨fun _ => p.2,fun b => (no ⟨p.1,ih.2 b⟩).elim⟩
        exact ⟨fun a => (no ⟨ih.1 a,q.1⟩).elim,fun _ => q.2⟩
    rcases (after (2*N+d) (by omega)).1 with p|q
    · exact Or.inl (eventually_atTop.mpr ⟨N,fun j hj => (chain j hj).1 p.1⟩)
    exact Or.inr (eventually_atTop.mpr ⟨N,fun j hj => (chain j hj).2 q.1⟩)
  exact ⟨fixed 0,fixed 1⟩

theorem merge_parity (ev : ∀ᶠ j in atTop, P (2*j)) (od : ∀ᶠ j in atTop, P (2*j+1)) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨N,after⟩ := eventually_atTop.mp (ev.and od)
  refine eventually_atTop.mpr ⟨2*N,fun n hn => ?_⟩
  have both := after (n/2) (by omega)
  have parity : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases parity with h|h
  · rw [h]
    exact both.1
  rw [h]
  exact both.2

end Matheron.DoubleTilt.Turn
